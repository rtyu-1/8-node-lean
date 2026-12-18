import Gamma.Fast
import Gamma.Recovery
import Gamma.Balance
import Gamma.Units
import Gamma.InputOutput
import Gamma.Rectangle
import Gamma.Symmetry
import Certificates.RaySum
import Metrics.PathLiftPrice

/-!
# Exact proof of the cost inequality on a symmetrized trace

Even columns contain joint ranks of packet selections, odd columns contain
sums of individual ranks in one directed class. The graph, cuts, selections,
coefficient signs and target are checked in Lean. No assumption of invariant
rates or invariant entropies is made on the input trace.
-/
namespace PaperTools.Net.Gamma

open Ray (Row eval)
variable {m : NCC41.Metric}

def ec (x : ℕ) := 2*x
def uc (x : ℕ) := 2*x+1

def sign (rev : Bool) (r : Row) : Row :=
  if rev then r.map fun p => (p.1,-p.2) else r

inductive Local where
  | cmi (x y z : ℕ)
  | mono (x y : ℕ)
  | bal (rev : Bool) (x y k : ℕ) (js : List ℕ)
  | recover (rev : Bool) (x y : ℕ) (path : List ℕ)
  | io (x y u : ℕ) (js : List ℕ)
  | split (u x a b allM : ℕ)

def Local.ok (m : NCC41.Metric) (cuts : Array CutMask) : Local → Bool
  | .cmi .. => true
  | .mono x y => sub x y
  | .bal _ x y k js => balanceOK m x y k && bitsOK y js
  | .recover _ x y path => recoverFast cuts x y path
  | .io x y u js => ioOK m x y u && bitsOK y js
  | .split u x a b allM => rectangleOK m u x a b allM

def Local.row : Local → Row
  | .cmi x y z =>
    [(ec (x ||| z),1),(ec (y ||| z),1),(ec z,-1),(ec (x ||| y ||| z),-1)]
  | .mono x y => [(ec y,1),(ec x,-1)]
  | .bal r x _ _ js => sign r ((ec x,1) :: (js.map fun j => (uc j,-1)))
  | .recover r x y _ => sign r [(ec x,1),(ec y,-1)]
  | .io x _ _ js => (ec 0,1) :: (ec x,-1) :: (js.map fun j => (uc j,1))
  | .split _ x a b allM => [(ec x,1),(ec allM,1),(ec (x ||| a),-1),(ec (x ||| b),-1)]

abbrev Perms := Array (Array ℕ)

inductive Fact where
  | basic (f : Local)
  | move (rev unit : Bool) (x y i : ℕ)

def permOK (m : NCC41.Metric) (ps : Perms) := ps.all (autoOK m)

def imageOK (ps : Perms) (x y i : ℕ) :=
  match ps[i]? with
  | none => false
  | some p => carriesFast p x y

def Fact.ok (m : NCC41.Metric) (cuts : Array CutMask) (ps : Perms) : Fact → Bool
  | .basic f => f.ok m cuts
  | .move _ true x y i => imageOK ps (1 <<< x) (1 <<< y) i
  | .move _ false x y i => imageOK ps x y i

def Fact.row : Fact → Row
  | .basic f => f.row
  | .move rev true x y _ => sign rev [(uc x,1),(uc y,-1)]
  | .move rev false x y _ => sign rev [(ec x,1),(ec y,-1)]

inductive Proof where
  | leaf (w : ℕ) (f : Fact)
  | node (l r : Proof)

def Proof.rows : Proof → Ray.Tree
  | .leaf w f => .leaf w f.row
  | .node l r => .branch l.rows r.rows

def Proof.ok (m : NCC41.Metric) (cuts : Array CutMask) (ps : Perms) : Proof → Bool
  | .leaf _ f => f.ok m cuts ps
  | .node l r => l.ok m cuts ps && r.ok m cuts ps

def target (m : NCC41.Metric) : Row :=
  (pairs m).map fun e => (uc (key e.1 e.2.1 e.2.2), factor m e)

def verify (m : NCC41.Metric) (cuts : Array CutMask) (ps : Perms) (d : ℕ) (t : Proof) :=
  cutTableOK m cuts && permOK m ps && t.ok m cuts ps && Ray.test d t.rows (target m)

noncomputable section

def State.value (c : State m) (j : ℕ) : ℝ :=
  if j % 2 = 0 then c.h (j/2) else c.units (1 <<< (j/2))

@[simp] theorem val_h (c : State m) (x : ℕ) : c.value (ec x) = c.h x := by
  unfold State.value ec
  rw [if_pos (by omega),show 2*x/2=x by omega]

@[simp] theorem val_u (c : State m) (j : ℕ) : c.value (uc j) = c.units (1 <<< j) := by
  unfold State.value uc
  rw [if_neg (by omega),show (2*j+1)/2=j by omega]

theorem signed {x : ℕ → ℝ} {r : Row} (rev : Bool) (h : eval x r = 0) :
    0 ≤ eval x (sign rev r) := by
  have op (s : Row) : eval x (s.map fun p => (p.1,-p.2)) = -eval x s := by
    induction s with
    | nil => simp
    | cons p s ih =>
      rw [List.map_cons,Ray.eval_cons,ih,Ray.eval_cons]
      simp [add_comm]
  cases rev <;> simp only [sign,Bool.false_eq_true,if_false,if_true,op,h,neg_zero,le_refl]

theorem negative (c : State m) (js : List ℕ) :
    eval c.value (js.map fun j => (uc j,-1)) =
      -(js.map fun j => c.units (1 <<< j)).sum := by
  induction js with
  | nil => simp
  | cons j js ih => simp [ih,add_comm]

theorem positive_sum (c : State m) (js : List ℕ) :
    eval c.value (js.map fun j => (uc j,1)) =
      (js.map fun j => c.units (1 <<< j)).sum := by
  induction js with
  | nil => simp
  | cons j js ih => simp [ih]

variable {cuts : Array CutMask} {ps : Perms}

theorem State.local_bound (c : State m) (hc : cutTableOK m cuts = true)
    (f : Local) (chk : f.ok m cuts = true) : 0 ≤ eval c.value f.row := by
  cases f with
  | cmi x y z =>
    simp [Local.row]
    linarith only [c.cmi x y z]
  | mono x y =>
    have eq := c.obs_sub (x := x) (y := y) chk
    unfold Knows at eq
    have h := c.run.laws.mono (c.obs x) (c.obs y)
    rw [NCC41.ZeroRecovery.join_comm,eq] at h
    simp [Local.row,State.h]
    linarith only [h]
  | bal r x y k js =>
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp chk
    apply signed
    have h := c.balance (x := x) (y := y) (kind := k) a
    rw [c.units_expand (js := js) b] at h
    simp [h,negative]
  | recover r x y path =>
    apply signed
    have h := c.recoverFast (x := x) (y := y) (path := path) hc chk
    simp [h]
  | io x y u js =>
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp chk
    have h := c.io (x := x) (y := y) (U := u) a
    rw [c.units_expand (js := js) b] at h
    simp [Local.row,positive_sum,c.h_zero]
    linarith only [h]
  | split u x a b allM =>
    have h := c.rectangle (U := u) (x := x) (a := a) (b := b) (allM := allM) chk
    simp [Local.row]
    linarith only [h]


def valueSum (cs : List (State m)) (i : ℕ) : ℝ := (cs.map fun c => c.value i).sum

theorem eval_sum (cs : List (State m)) (r : Row) :
    eval (valueSum cs) r = (cs.map fun c => eval c.value r).sum := by
  induction r with
  | nil => simp
  | cons p r ih =>
    simp only [Ray.eval_cons,ih,valueSum,List.sum_map_add]
    have aux (l : List (State m)) : (p.2 : ℝ) * (l.map fun c => c.value p.1).sum =
        (l.map fun c => (p.2 : ℝ) * c.value p.1).sum := by
      induction l with
      | nil => simp
      | cons a l ih => rw [List.map_cons,List.sum_cons,mul_add,ih,List.map_cons,List.sum_cons]
    rw [aux]

def Invariant (cs : List (State m)) :=
  ∀ (p : Array ℕ) (x y : ℕ), autoOK m p = true → carriesFast p x y = true →
    (cs.map (fun d => d.h x)).sum = (cs.map (fun d => d.h y)).sum ∧
    (cs.map (fun d => d.units x)).sum = (cs.map (fun d => d.units y)).sum

theorem image_exists {x y i : ℕ} (ha : permOK m ps = true)
    (hi : imageOK ps x y i = true) :
    ∃ p, autoOK m p = true ∧ carriesFast p x y = true := by
  unfold imageOK at hi
  split at hi
  · contradiction
  · rename_i p h
    obtain ⟨lt,rfl⟩ := Array.getElem?_eq_some_iff.mp h
    exact ⟨_,Array.all_eq_true.mp ha _ lt,hi⟩

theorem fact_valid {cs : List (State m)} (inv : Invariant cs)
    (hc : cutTableOK m cuts = true) (ha : permOK m ps = true)
    (f : Fact) (ok : f.ok m cuts ps = true) : 0 ≤ eval (valueSum cs) f.row := by
  cases f with
  | basic g =>
    rw [eval_sum]
    apply List.sum_nonneg
    intro x hx
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp hx
    exact c.local_bound hc g ok
  | move r unit x y i =>
    cases unit
    · obtain ⟨p,a,b⟩ := image_exists (x := x) (y := y) (i := i) ha ok
      apply signed
      have eq := (inv p x y a b).1
      simp [valueSum,eq]
    · obtain ⟨p,a,b⟩ := image_exists (x := 1 <<< x) (y := 1 <<< y) (i := i) ha ok
      apply signed
      have eq := (inv p _ _ a b).2
      simp [valueSum,eq]

theorem tree_valid {cs : List (State m)} (inv : Invariant cs)
    (hc : cutTableOK m cuts = true) (ha : permOK m ps = true)
    (t : Proof) (ok : t.ok m cuts ps = true) : Ray.Valid (valueSum cs) t.rows := by
  induction t with
  | leaf w f => exact fact_valid inv hc ha f ok
  | node l r hl hr =>
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
    exact ⟨hl a,hr b⟩

theorem target_eval (c : State m) (size : m.n ≤ 16) :
    eval c.value (target m) = c.costGap := by
  unfold State.costGap
  rw [c.gap size]
  simp only [Ray.eval,target,List.map_map,Function.comp_def,val_u]

/-- All copies in the orbit have exactly the same cost gap. Thus an
inequality for the sum over the orbit also holds on the initial trace. -/
theorem checked {d : ℕ} {t : Proof} (hm : m.Valid) (size : m.n ≤ 16)
    (ok : verify m cuts ps d t = true) : NormalBound m := by
  intro H s p run fresh hs hp
  let c : State m := ⟨H,s,p,run,fresh,hs,hp,hm⟩
  obtain ⟨cs,ne,gaps,inv⟩ := symmetrize c
  have invariance : Invariant cs := fun p x y a b =>
    inv p x y a (carries_of_fast c size a b)
  obtain ⟨both,arith⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨tab,rows⟩ := Bool.and_eq_true_iff.mp both
  obtain ⟨hc,ha⟩ := Bool.and_eq_true_iff.mp tab
  have lower := Ray.sound (valueSum cs) d t.rows (target m) arith
    (tree_valid invariance hc ha t rows)
  rw [eval_sum] at lower
  have eq : cs.map (fun a => eval a.value (target m)) = cs.map (fun _ => c.costGap) :=
    List.map_congr_left (fun a ha => (target_eval a size).trans (gaps a ha))
  rw [eq,List.map_const',List.sum_replicate, nsmul_eq_mul] at lower
  have pos : (0 : ℝ) < cs.length := by exact_mod_cast (List.length_pos_iff.mpr ne)
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right lower pos)

#print axioms checked
end
end PaperTools.Net.Gamma
