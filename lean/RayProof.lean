import Certificates.RayBitboard
import Certificates.RayBalance
import Certificates.RayUnits
import Certificates.RaySum
import Metrics.PathLiftPrice

/-! Each certificate is a tree of instructions. Integer rows are computed
from the instructions and interpreted on one common normalized code. -/
namespace PaperTools.Net.Ray
variable {m : NCC41.Metric}

inductive Fact where
  | cmi (x y z : ℕ)
  | recs (xs : List ℕ) (q : ℕ) (js : List ℕ)
  | eq (x y : ℕ) (path : List ℕ) (rev : Bool)
  | bal (x y kind : ℕ) (js : List ℕ) (rev : Bool)

def Fact.accept (m : NCC41.Metric) (M E : ℕ) : Fact → Bool
  | .cmi .. => true
  | .recs xs q js => available m xs q && bitsOK q js
  | .eq x y path _ => recoverBits M E x y path
  | .bal x y kind js _ => balanceOK m x y kind && bitsOK y js

def eCol (x : ℕ) := 2*x
def uCol (j : ℕ) := 2*j + 1
def opposite (r : Row) : Row := r.map fun p => (p.1,-p.2)
def sign (rev : Bool) (r : Row) := if rev then opposite r else r

def Fact.row : Fact → Row
  | .cmi x y z =>
    [(eCol (x ||| z),1),(eCol (y ||| z),1),(eCol z,-1),(eCol (x ||| y ||| z),-1)]
  | .recs xs _ js =>
    (xs.map fun x => (eCol x,1)) ++ [(eCol (xs.foldr (· ||| ·) 0),-1)] ++
      (js.map fun j => (uCol j,-1))
  | .eq x y _ rev => sign rev [(eCol x,1),(eCol y,-1)]
  | .bal x _ _ js rev => sign rev ((eCol x,1) :: (js.map fun j => (uCol j,-1)))

def target (m : NCC41.Metric) : Row :=
  (pairs m).map fun e => (uCol (key e.1 e.2.1 e.2.2), factor m e)

inductive ProofTree where
  | leaf (k : ℕ) (f : Fact)
  | node (a b : ProofTree)

def ProofTree.rows : ProofTree → Tree
  | .leaf k f => .leaf k f.row
  | .node a b => .branch a.rows b.rows

def ProofTree.check (m : NCC41.Metric) (M E : ℕ) : ProofTree → Bool
  | .leaf _ f => f.accept m M E
  | .node a b => a.check m M E && b.check m M E

def verify (m : NCC41.Metric) (M E : ℕ) (d : ℕ) (t : ProofTree) : Bool :=
  supportOK m M E && t.check m M E && test d t.rows (target m)

noncomputable section
def State.value (c : State m) (j : ℕ) : ℝ :=
  if j % 2 = 0 then c.h (j/2) else c.units (1 <<< (j/2))

@[simp] theorem State.ent_col (c : State m) (x : ℕ) : c.value (eCol x) = c.h x := by
  unfold value eCol
  rw [if_pos (by omega),show 2*x/2=x by omega]

@[simp] theorem State.bit_col (c : State m) (j : ℕ) :
    c.value (uCol j) = c.units (1 <<< j) := by
  unfold value uCol
  rw [if_neg (by omega),show (2*j+1)/2=j by omega]

theorem signed {x : ℕ → ℝ} {r : Row} (rev : Bool) (h : eval x r = 0) :
    0 ≤ eval x (sign rev r) := by
  have op (s : Row) : eval x (opposite s) = -eval x s := by
    induction s with
    | nil => simp [opposite]
    | cons p s ih =>
      rw [show opposite (p :: s) = (p.1,-p.2) :: opposite s from rfl]
      simp only [eval_cons,ih,Int.cast_neg,neg_mul,neg_add]
  cases rev <;> simp [sign,op,h]

theorem State.minus (c : State m) (js : List ℕ) :
    eval c.value (js.map fun j => (uCol j,-1)) =
      -(js.map fun j => c.units (1 <<< j)).sum := by
  induction js with
  | nil => simp
  | cons j js ih => simp [ih,add_comm]

theorem State.plus (c : State m) (xs : List ℕ) :
    eval c.value (xs.map fun x => (eCol x,1)) = (xs.map c.h).sum := by
  induction xs with
  | nil => simp
  | cons j js ih => simp [ih]

variable {M E : ℕ}
theorem State.local_rule (c : State m) (ok : supportOK m M E = true)
    (f : Fact) (chk : f.accept m M E = true) : 0 ≤ eval c.value f.row := by
  cases f with
  | cmi x y z =>
    simp [Fact.row]
    linarith only [c.cmi x y z]
  | recs xs q js =>
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp chk
    have h := c.records xs q a
    rw [c.units_expand (js := js) b] at h
    simp [Fact.row,c.minus,c.plus]
    linarith only [h]
  | eq x y path rev =>
    apply signed
    have h := c.recoverBits (x := x) (y := y) (path := path) ok chk
    simp [h]
  | bal x y kind js rev =>
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp chk
    apply signed
    have h := c.balance (x := x) (y := y) (kind := kind) a
    rw [c.units_expand (js := js) b] at h
    simp [h,c.minus]

theorem State.tree (c : State m) (ok : supportOK m M E = true)
    (t : ProofTree) (h : t.check m M E = true) : Valid c.value t.rows := by
  induction t with
  | leaf k f => exact c.local_rule ok f h
  | node a b ia ib =>
    obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp h
    exact ⟨ia l,ib r⟩

theorem normal {t : ProofTree} {d : ℕ} (valid : m.Valid) (size : m.n ≤ 8)
    (checked : verify m M E d t = true) : NormalBound m := by
  intro H s p run fresh hs hp
  let c : State m := ⟨H,s,p,run,fresh,hs,hp,valid⟩
  obtain ⟨both,arith⟩ := Bool.and_eq_true_iff.mp checked
  obtain ⟨cuts,rows⟩ := Bool.and_eq_true_iff.mp both
  have lower := sound c.value d t.rows (target m) arith (c.tree cuts t rows)
  apply sub_nonneg.mp
  rw [c.gap size]
  simpa only [eval,target,List.map_map,Function.comp_def, State.bit_col] using lower
end
end PaperTools.Net.Ray
