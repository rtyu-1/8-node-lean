import Entropy.MaskLaw

/-!
# Disjoint mask coordinates for transmissions

The first N positions hold one new bit for each time slot.  All older
observations are shifted past them, with the empty mask kept canonical.
Splitting a mask into new and old coordinates commutes with joint observation.
-/

namespace PaperTools.Principal
open NCC41.ZeroRecovery

def pad (N : Nat) (m : Mask) : Mask :=
  if m = [] then [] else List.replicate N false ++ m

def token (t : Nat) : Mask := List.replicate t false ++ [true]

def marks (N : Nat) (m : Mask) : Finset Nat :=
  (Finset.range N).filter (fun i => m[i]?.getD false)

theorem pad_nil (N : Nat) : pad N [] = [] := by simp [pad]

private theorem shift_join (N : Nat) (m x : Mask) :
    List.replicate N false ++ join m x =
      join (List.replicate N false ++ m) (List.replicate N false ++ x) := by
  induction N with
  | zero => rfl
  | succ N ih => simp only [List.replicate_succ, List.cons_append, join, Bool.false_or, ih]

theorem pad_join (N : Nat) (m x : Mask) :
    pad N (join m x) = join (pad N m) (pad N x) := by
  cases m with
  | nil => rw [pad_nil, zero_join, zero_join]
  | cons b m =>
    cases x with
    | nil => rw [pad_nil, join_zero, join_zero]
    | cons d x =>
      have ne : join (b :: m) (d :: x) ≠ [] := by simp [join]
      simp only [pad, if_neg ne, List.cons_ne_nil, ↓reduceIte]
      exact shift_join N _ _

theorem drop_join (N : Nat) (m x : Mask) :
    (join m x).drop N = join (m.drop N) (x.drop N) := by
  induction N generalizing m x with
  | zero => rfl
  | succ N ih =>
    cases m with
    | nil => rw [zero_join, List.drop_nil, zero_join]
    | cons b m =>
      cases x with
      | nil => rw [join_zero, List.drop_nil, join_zero]
      | cons d x => exact ih m x

private theorem bit_join (i : Nat) (m x : Mask) :
    (join m x)[i]?.getD false = (m[i]?.getD false || x[i]?.getD false) := by
  induction i generalizing m x with
  | zero => cases m <;> cases x <;> simp [join]
  | succ i ih =>
    cases m with
    | nil => simp [zero_join]
    | cons b m =>
      cases x with
      | nil => simp [join_zero]
      | cons d x => exact ih m x

theorem marks_join (N : Nat) (m x : Mask) :
    marks N (join m x) = marks N m ∪ marks N x := by
  ext i
  simp only [marks, Finset.mem_filter, Finset.mem_union, bit_join, Bool.or_eq_true]
  exact and_or_left

theorem drop_pad (N : Nat) (m : Mask) : (pad N m).drop N = m := by
  by_cases h : m = []
  · simp [h, pad_nil]
  · rw [pad, if_neg h]
    induction N with
    | zero => rfl
    | succ N ih =>
      rw [List.replicate_succ]
      exact ih

theorem marks_nil (N : Nat) : marks N [] = ∅ := by
  ext i
  simp [marks]

private theorem bit_shift (m : Mask) {i N : Nat} (h : i < N) :
    (List.replicate N false ++ m)[i]?.getD false = false := by
  induction N generalizing i with
  | zero => exact (Nat.not_lt_zero i h).elim
  | succ N ih =>
    rw [List.replicate_succ]
    cases i with
    | zero => rfl
    | succ i => exact ih (Nat.lt_of_succ_lt_succ h)

theorem marks_pad (N : Nat) (m : Mask) : marks N (pad N m) = ∅ := by
  by_cases h : m = []
  · rw [h, pad_nil, marks_nil]
  · rw [pad, if_neg h]
    apply Finset.eq_empty_of_forall_notMem
    intro i hi
    obtain ⟨hi, hb⟩ := Finset.mem_filter.mp hi
    rw [bit_shift m (Finset.mem_range.mp hi)] at hb
    contradiction

theorem drop_token {t N : Nat} (h : t < N) : (token t).drop N = [] := by
  apply List.drop_eq_nil_of_le
  simpa [token] using h

private theorem bit_token (i t : Nat) :
    (token t)[i]?.getD false = true ↔ i = t := by
  induction t generalizing i with
  | zero => cases i <;> simp [token]
  | succ t ih =>
    have e : token (t+1) = false :: token t := by
      simp [token, List.replicate_succ]
    rw [e]
    cases i with
    | zero => simp
    | succ i => rw [Nat.succ.injEq]; exact ih i

theorem marks_token {t N : Nat} (h : t < N) : marks N (token t) = {t} := by
  ext i
  rw [marks, Finset.mem_filter, Finset.mem_range, Finset.mem_singleton, bit_token]
  exact ⟨And.right, fun e => ⟨e.symm ▸ h, e⟩⟩

#print axioms pad_join
#print axioms drop_join
#print axioms marks_join
#print axioms drop_pad
#print axioms marks_pad
#print axioms drop_token
#print axioms marks_token
end PaperTools.Principal
