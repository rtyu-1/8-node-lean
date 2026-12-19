import Std

/-!
# Finite linear inequalities over an ordered field

Fourier–Motzkin elimination for nonnegative unknowns. Rows are indexed by
a type `Y` on which we can form nonnegative linear combinations. In the
routing application, these indices record edge prices and session rewards.
-/

namespace K33e.LP

open Lean.Grind

variable {R X Y : Type} [Field R]

/-- A finite weighted sum, with one contribution per list entry. -/
def bill (xs : List X) (w f : X → R) : R :=
  match xs with
  | [] => 0
  | x :: rest => w x * f x + bill rest w f

theorem bill_linear (xs : List X) (w u v f : X → R) (a c : R)
    (hw : ∀ i, w i = a * u i + c * v i) :
    bill xs w f = a * bill xs u f + c * bill xs v f := by
  induction xs with
  | nil => simp only [bill, Semiring.mul_zero, Semiring.add_zero]
  | cons x xs ih =>
    simp only [bill, hw, ih]
    grind only

variable [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]

/-- The tightest lower bound is attained by zero or by a negative row. -/
private theorem lower_bound (rows : List Y) (a b : Y → R) :
    ∃ t : R, 0 ≤ t ∧ (∀ y ∈ rows, a y < 0 → a y * t ≤ b y) ∧
      (t = 0 ∨ ∃ y ∈ rows, a y < 0 ∧ a y * t = b y) := by
  induction rows with
  | nil => exact ⟨0, Std.le_refl _, by simp, .inl rfl⟩
  | cons y rows ih =>
    obtain ⟨t, ht, hrows, heq⟩ := ih
    by_cases change : a y < 0 ∧ ¬a y * t ≤ b y
    · let s := b y / a y
      have hs : a y * s = b y := by
        rw [CommSemiring.mul_comm, Field.div_mul_cancel (Preorder.ne_of_lt change.1)]
      have hts : t ≤ s := by
        apply (Field.IsOrdered.mul_le_mul_iff_of_neg_left change.1).mp
        rw [hs]
        exact Preorder.le_of_lt (LinearOrder.lt_of_not_le change.2)
      refine ⟨s, Std.le_trans ht hts, ?_, .inr ⟨y, by simp, change.1, hs⟩⟩
      intro z hz hzneg
      rcases List.mem_cons.mp hz with rfl | hz
      · rw [hs]; exact Std.le_refl _
      · exact Std.le_trans
          (OrderedRing.mul_le_mul_of_nonpos_left hts (Preorder.le_of_lt hzneg))
          (hrows z hz hzneg)
    · refine ⟨t, ht, ?_, ?_⟩
      · intro z hz hzneg
        rcases List.mem_cons.mp hz with rfl | hz
        · exact Classical.byContradiction fun h => change ⟨hzneg, h⟩
        · exact hrows z hz hzneg
      · rcases heq with heq | ⟨z, hz, hneg, tight⟩
        · exact .inl heq
        · exact .inr ⟨z, List.mem_cons_of_mem y hz, hneg, tight⟩

/-- Compatibility of the upper and lower bounds permits back substitution. -/
theorem one_variable (rows : List Y) (a b : Y → R)
    (hi : ∀ y ∈ rows, 0 ≤ a y → 0 ≤ b y)
    (cross : ∀ p ∈ rows, ∀ n ∈ rows, 0 < a p → a n < 0 →
      0 ≤ -(a n) * b p + a p * b n) :
    ∃ t : R, 0 ≤ t ∧ ∀ y ∈ rows, a y * t ≤ b y := by
  obtain ⟨t, ht, lo, tight⟩ := lower_bound rows a b
  refine ⟨t, ht, ?_⟩
  intro p hp
  rcases LinearOrder.trichotomy (a p) 0 with h | h | h
  · exact lo p hp h
  · have h0 := hi p hp (by rw [h]; exact Std.le_refl _)
    rw [h, Semiring.zero_mul]
    exact h0
  · rcases tight with h0 | ⟨n, hn, hneg, heq⟩
    · rw [h0, Semiring.mul_zero]
      exact hi p hp (Preorder.le_of_lt h)
    · have hc := cross p hp n hn h hneg
      rw [← heq] at hc
      apply (Field.IsOrdered.mul_le_mul_iff_of_neg_left hneg).mp
      apply OrderedAdd.sub_nonneg_iff.mp
      rw [show a n * (a p * t) - a n * b p = -(a n) * b p + a p * (a n * t) by
        grind only]
      exact hc

/-- Changing one coordinate affects exactly its occurrences in the list.
Keeping the multiplicity in the coefficient field avoids a NoDup hypothesis. -/
private theorem multiplicity [DecidableEq X] (xs : List X) (x : X) :
    ∃ m : R, 0 ≤ m ∧ ∀ (w f : X → R) (z : R),
      bill xs w (fun i => if i = x then z else f i) =
        bill xs w f + w x * (z - f x) * m := by
  induction xs with
  | nil =>
    exact ⟨0, Std.le_refl _, fun w f z => by simp only [bill, Semiring.mul_zero, Semiring.add_zero]⟩
  | cons i xs ih =>
    obtain ⟨m, hm, h⟩ := ih
    by_cases e : i = x
    · subst i
      refine ⟨1 + m, by grind only, fun w f z => ?_⟩
      simp only [bill, h, if_true]
      grind only
    · refine ⟨m, hm, fun w f z => ?_⟩
      simp only [bill, h, if_neg e]
      grind only

/-- If a column is repeated, split the aggregate assigned to it evenly.
The construction is simultaneous for every row of the system. -/
private theorem extend_solution (xs : List X) (x : X) (f : X → R)
    (hf : ∀ i, 0 ≤ f i) (t : R) (ht : 0 ≤ t) :
    ∃ g : X → R, (∀ i, 0 ≤ g i) ∧
      ∀ w, bill (x :: xs) w g = w x * t + bill xs w f := by
  classical
  obtain ⟨m, hm, h⟩ := multiplicity (R := R) xs x
  let z := (t + f x * m) / (1 + m)
  have hp : 0 < 1 + m := by grind only
  have he : z * (1 + m) = t + f x * m :=
    Field.div_mul_cancel (Preorder.ne_of_gt hp)
  have hz : 0 ≤ z := by
    apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right hp).mp
    rw [Semiring.zero_mul, he]
    have hfm := OrderedRing.mul_nonneg (hf x) hm
    grind only
  refine ⟨fun i => if i = x then z else f i, ?_, ?_⟩
  · intro i
    dsimp only
    split
    · exact hz
    · exact hf i
  · intro w
    simp only [bill, if_true, h]
    have e : t = z * (1 + m) - f x * m := by grind only
    rw [e]
    grind only

/-- Nonnegative linear combinations of rows, with compatible evaluation. -/
structure Rows (R X Y : Type) [Field R] where
  a : Y → X → R
  b : Y → R
  mix : R → Y → R → Y → Y
  mix_a : ∀ u p v n i, a (mix u p v n) i = u * a p i + v * a n i
  mix_b : ∀ u p v n, b (mix u p v n) = u * b p + v * b n

namespace Rows

variable (M : Rows R X Y)

/-- Invariants on dual certificates are preserved by nonnegative combinations. -/
def Closed (valid : Y → Prop) : Prop :=
  ∀ u p v n, 0 ≤ u → valid p → 0 ≤ v → valid n → valid (M.mix u p v n)

/-- Eliminate column `x`. Keep each row with nonnegative coefficient and
add the row obtained by cancelling each pair of opposite signs. -/
private noncomputable def project (x : X) (rows : List Y) : List Y := by
  classical
  exact rows.filter (fun p => decide (0 ≤ M.a p x)) ++
    (rows.filter (fun p => decide (0 < M.a p x))).flatMap fun p =>
      (rows.filter (fun n => decide (M.a n x < 0))).map fun n =>
        M.mix (-(M.a n x)) p (M.a p x) n

omit [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R] in
private theorem mem_project (x : X) (rows : List Y) (y : Y) :
    y ∈ M.project x rows ↔
      (y ∈ rows ∧ 0 ≤ M.a y x) ∨
      ∃ p, (p ∈ rows ∧ 0 < M.a p x) ∧
      ∃ n, (n ∈ rows ∧ M.a n x < 0) ∧
        M.mix (-(M.a n x)) p (M.a p x) n = y := by
  simp only [project, List.mem_append, List.mem_filter, decide_eq_true_eq,
    List.mem_flatMap, List.mem_map]

private theorem project_valid (x : X) (rows : List Y) (valid : Y → Prop)
    (hm : M.Closed valid) (hr : ∀ y ∈ rows, valid y) :
    ∀ y ∈ M.project x rows, valid y ∧ 0 ≤ M.a y x := by
  intro y hy
  rcases (M.mem_project x rows y).mp hy with
    ⟨hy, h⟩ | ⟨p, ⟨hp, pos⟩, n, ⟨hn, neg⟩, rfl⟩
  · exact ⟨hr y hy, h⟩
  · refine ⟨hm _ _ _ _ (OrderedAdd.neg_nonneg_iff.mpr (Preorder.le_of_lt neg))
      (hr p hp) (Preorder.le_of_lt pos) (hr n hn), ?_⟩
    rw [M.mix_a, Ring.neg_mul, CommSemiring.mul_comm (M.a p x)]
    grind only

private theorem closed_after (x : X) (valid : Y → Prop) (hm : M.Closed valid) :
    M.Closed (fun y => valid y ∧ 0 ≤ M.a y x) := by
  intro u p v n hu hp hv hn
  refine ⟨hm u p v n hu hp.1 hv hn.1, ?_⟩
  rw [M.mix_a]
  have l := OrderedRing.mul_nonneg hu hp.2
  have r := OrderedRing.mul_nonneg hv hn.2
  grind only

private theorem restore (x : X) (xs : List X) (rows : List Y)
    (f : X → R) (hf : ∀ i, 0 ≤ f i)
    (h : ∀ y ∈ M.project x rows, bill xs (M.a y) f ≤ M.b y) :
    ∃ g : X → R, (∀ i, 0 ≤ g i) ∧ ∀ y ∈ rows, bill (x :: xs) (M.a y) g ≤ M.b y := by
  let slack := fun y => M.b y - bill xs (M.a y) f
  have hs : ∀ y ∈ M.project x rows, 0 ≤ slack y :=
    fun y hy => OrderedAdd.sub_nonneg_iff.mpr (h y hy)
  have linear : ∀ u p v n, slack (M.mix u p v n) = u * slack p + v * slack n := by
    intro u p v n
    unfold slack
    rw [M.mix_b, bill_linear xs _ _ _ _ _ _ (M.mix_a u p v n)]
    grind only
  have ub : ∀ y ∈ rows, 0 ≤ M.a y x → 0 ≤ slack y := by
    intro y hy hyx
    exact hs y ((M.mem_project x rows y).mpr (.inl ⟨hy, hyx⟩))
  have cross : ∀ p ∈ rows, ∀ n ∈ rows, 0 < M.a p x → M.a n x < 0 →
      0 ≤ -(M.a n x) * slack p + M.a p x * slack n := by
    intro p hp n hn pos neg
    rw [← linear]
    exact hs _ ((M.mem_project x rows _).mpr (.inr ⟨p, ⟨hp, pos⟩, n, ⟨hn, neg⟩, rfl⟩))
  obtain ⟨t, ht, htrows⟩ := one_variable rows (fun y => M.a y x) slack ub cross
  obtain ⟨g, hg, he⟩ := extend_solution xs x f hf t ht
  refine ⟨g, hg, fun y hy => ?_⟩
  rw [he]
  have ht' : M.a y x * t ≤ M.b y - bill xs (M.a y) f := htrows y hy
  grind only

/-- A finite system with nonnegative variables either has a solution or
has a valid row with nonnegative coefficients and negative right hand side. -/
theorem alternative (xs : List X) (rows : List Y) (valid : Y → Prop)
    (hm : M.Closed valid) (hr : ∀ y ∈ rows, valid y) :
    (∃ f : X → R, (∀ i, 0 ≤ f i) ∧ ∀ y ∈ rows, bill xs (M.a y) f ≤ M.b y) ∨
    (∃ y, valid y ∧ (∀ i ∈ xs, 0 ≤ M.a y i) ∧ M.b y < 0) := by
  induction xs generalizing rows valid with
  | nil =>
    by_cases h : ∃ y ∈ rows, M.b y < 0
    · obtain ⟨y, hy, hneg⟩ := h
      exact .inr ⟨y, hr y hy, by simp, hneg⟩
    · exact .inl ⟨fun _ => 0, fun _ => Std.le_refl _,
        fun y hy => LinearOrder.le_of_not_lt (fun hneg => h ⟨y, hy, hneg⟩)⟩
  | cons x xs ih =>
    rcases ih (M.project x rows) _ (M.closed_after x valid hm)
      (M.project_valid x rows valid hm hr) with ⟨f, hf, h⟩ | ⟨y, ⟨hy, hx⟩, hxs, hneg⟩
    · exact .inl (M.restore x xs rows f hf h)
    · refine .inr ⟨y, hy, ?_, hneg⟩
      intro i hi
      rcases List.mem_cons.mp hi with rfl | hi
      · exact hx
      · exact hxs i hi

end Rows
end K33e.LP
