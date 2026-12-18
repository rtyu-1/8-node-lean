import Certificates.RayState

/-!
# Exact sparse cancellation of certificate rows

Every entry consists of a column number and an integer coefficient.
Leaves are sorted locally, adding duplicate columns. Interior nodes
merge two sparse lists and drop exact cancellations immediately. The
kernel only compares, adds and multiplies natural numbers while checking
the sum. The valuation proof works for arbitrary orders of the columns.
-/
namespace PaperTools.Net.Ray

abbrev Row := List (ℕ × ℤ)
noncomputable def eval (x : ℕ → ℝ) (r : Row) : ℝ :=
  (r.map fun p => (p.2 : ℝ) * x p.1).sum

@[simp] theorem eval_nil (x : ℕ → ℝ) : eval x [] = 0 := rfl

@[simp] theorem eval_cons (x : ℕ → ℝ) (a : ℕ × ℤ) (r : Row) :
    eval x (a :: r) = (a.2 : ℝ) * x a.1 + eval x r := rfl

@[simp] theorem eval_append (x : ℕ → ℝ) (r s : Row) :
    eval x (r ++ s) = eval x r + eval x s := by
  simp [eval]

inductive Tree where
  | leaf (k : ℕ) (r : Row)
  | branch (s t : Tree)

def Valid (x : ℕ → ℝ) : Tree → Prop
  | .leaf _ r => 0 ≤ eval x r
  | .branch s t => Valid x s ∧ Valid x t

namespace Sparse

inductive Cols where
  | nil
  | cons (key pos neg : ℕ) (tail : Cols)

def push (i p n : ℕ) (s : Cols) : Cols :=
  if Nat.beq p n then s else .cons i p n s

def insert (i p n : ℕ) (rest : Cols → Cols) : Cols → Cols
  | .nil => push i p n (rest .nil)
  | .cons j a b s =>
    if Nat.beq i j then push j (p+a) (n+b) (rest s)
    else if Nat.ble i j then push i p n (rest (.cons j a b s))
    else .cons j a b (insert i p n rest s)

def merge : Cols → Cols → Cols
  | .nil, s => s
  | .cons i p n r, s => insert i p n (merge r) s

/-- The multiplier is p - n. Negative integers exchange its two parts. -/
def scale (p n : ℕ) : Row → Cols
  | [] => .nil
  | (i,.ofNat k) :: r => insert i (p*k) (n*k) id (scale p n r)
  | (i,.negSucc k) :: r => insert i (n*(k+1)) (p*(k+1)) id (scale p n r)

def pack : Tree → Cols
  | .leaf k r => scale k 0 r
  | .branch s t => merge (pack s) (pack t)

def empty : Cols → Bool
  | .nil => true
  | .cons .. => false

end Sparse

open Sparse

def test (d : ℕ) (tree : Tree) (target : Row) : Bool :=
  Nat.ble 1 d && empty (merge (pack tree) (scale 0 d target))

namespace Sparse

noncomputable def value (x : ℕ → ℝ) : Cols → ℝ
  | .nil => 0
  | .cons i p n r => ((p : ℝ) - n) * x i + value x r

theorem push_value (x : ℕ → ℝ) (i p n : ℕ) (r : Cols) :
    value x (push i p n r) = ((p : ℝ) - n) * x i + value x r := by
  unfold push
  split
  · next h => simp [Nat.eq_of_beq_eq_true h]
  · rfl

theorem insert_value (x : ℕ → ℝ) (i p n : ℕ) (rest : Cols → Cols) (z : ℝ)
    (h : ∀ s, value x (rest s) = z + value x s) (s : Cols) :
    value x (insert i p n rest s) = ((p : ℝ) - n) * x i + (z + value x s) := by
  induction s with
  | nil => rw [insert,push_value,h]
  | cons j a b s ih =>
    rw [insert]
    split
    · next eq =>
      rw [push_value,h,Nat.eq_of_beq_eq_true eq,value,Nat.cast_add,Nat.cast_add]
      ring
    · split
      · rw [push_value,h]
      · rw [value,ih,value]
        ring

theorem merge_value (x : ℕ → ℝ) (r s : Cols) :
    value x (merge r s) = value x r + value x s := by
  induction r generalizing s with
  | nil => rw [merge,value,zero_add]
  | cons i p n r ih =>
    rw [merge,insert_value x i p n _ _ ih,value,add_assoc]

theorem scale_value (x : ℕ → ℝ) (p n : ℕ) (r : Row) :
    value x (scale p n r) = ((p : ℝ) - n) * eval x r := by
  have h (s : Cols) : value x (id s) = 0 + value x s := (zero_add _).symm
  induction r with
  | nil => rw [scale,value,eval_nil,mul_zero]
  | cons a r ih =>
    obtain ⟨i,k⟩ := a
    cases k with
    | ofNat k =>
      rw [scale,insert_value _ _ _ _ _ _ h,ih,eval_cons]
      simp only [Int.ofNat_eq_natCast,Int.cast_natCast,Nat.cast_mul]
      ring
    | negSucc k =>
      rw [scale,insert_value _ _ _ _ _ _ h,ih,eval_cons]
      simp only [Int.cast_negSucc,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
      ring

theorem lower (x : ℕ → ℝ) (tree : Tree) (h : Valid x tree) :
    0 ≤ value x (pack tree) := by
  induction tree with
  | leaf k r =>
    rw [pack,scale_value,Nat.cast_zero,sub_zero]
    exact mul_nonneg (Nat.cast_nonneg _) h
  | branch s t ih jh =>
    rw [pack,merge_value]
    exact add_nonneg (ih h.1) (jh h.2)

theorem empty_value (x : ℕ → ℝ) {r : Cols} (h : empty r = true) :
    value x r = 0 := by
  cases r with
  | nil => rfl
  | cons => contradiction

end Sparse

theorem sound (x : ℕ → ℝ) (d : ℕ) (tree : Tree) (target : Row)
    (ok : test d tree target = true) (v : Valid x tree) : 0 ≤ eval x target := by
  obtain ⟨hd,he⟩ := Bool.and_eq_true_iff.mp ok
  have h := empty_value x he
  rw [merge_value,scale_value,Nat.cast_zero,zero_sub,neg_mul,← sub_eq_add_neg] at h
  have pos : (0 : ℝ) < d := by exact_mod_cast (show 0 < d from Nat.le_of_ble_eq_true hd)
  apply nonneg_of_mul_nonneg_right _ pos
  rw [← sub_eq_zero.mp h]
  exact lower x tree v

#print axioms sound
end PaperTools.Net.Ray
