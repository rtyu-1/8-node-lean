import K33e.Wheel.WheelMetric

/-! Distance to the hub at additional positions along the rim.
The lower envelope of the cones based at the old points interpolates
their values, even at zero-length arcs. -/
namespace K33e.Wheel.Theta
noncomputable section

variable {V : Type} {m : ℝ} {t p : V → ℝ}

private theorem list_minimum (f : V → ℝ) (vs : List V) (ne : vs ≠ []) :
    ∃ x ∈ vs, ∀ y ∈ vs, f x ≤ f y := by
  induction vs with
  | nil => contradiction
  | cons v vs ih =>
    by_cases e : vs = []
    · subst vs; exact ⟨v, by simp, by simp⟩
    obtain ⟨x, hx, small⟩ := ih e
    rcases le_total (f v) (f x) with h|h
    · refine ⟨v, .head _, ?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl|p
      · exact le_rfl
      · exact h.trans (small y p)
    · refine ⟨x, .tail _ hx, ?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl|p
      · exact h
      · exact small y p

theorem circle_nonneg {u v : ℝ} (hu : 0 ≤ u ∧ u ≤ 2*m) (hv : 0 ≤ v ∧ v ≤ 2*m) :
    0 ≤ circleDist m u v := by
  refine le_min (abs_nonneg _) (sub_nonneg.mpr ?_)
  rw [abs_le]
  constructor <;> linarith only [hu.1, hu.2, hv.1, hv.2]

theorem circle_extension (vs : List V) (hm : 0 ≤ m)
    (bounds : ∀ x ∈ vs, 0 ≤ t x ∧ t x ≤ 2*m)
    (positive : ∀ x ∈ vs, 0 ≤ p x)
    (lip : ∀ x ∈ vs, ∀ y ∈ vs, |p x-p y| ≤ circleDist m (t x) (t y)) :
    ∃ P : ℝ → ℝ, (∀ x ∈ vs, P (t x) = p x) ∧ (∀ u, 0 ≤ P u) ∧
      ∀ u v, 0 ≤ u ∧ u ≤ 2*m → 0 ≤ v ∧ v ≤ 2*m → |P u-P v| ≤ circleDist m u v := by
  by_cases e : vs = []
  · subst vs
    refine ⟨fun _ => 0, by simp, fun _ => le_rfl, ?_⟩
    intro u v hu hv
    rw [sub_self, abs_zero]
    exact circle_nonneg hu hv
  let F := fun u x => p x + circleDist m u (t x)
  let pick := fun u => Classical.choose (list_minimum (F u) vs e)
  have mem : ∀ u, pick u ∈ vs := fun u => (Classical.choose_spec (list_minimum (F u) vs e)).1
  let P := fun u => max 0 (F u (pick u))
  have eq : ∀ u, 0 ≤ u ∧ u ≤ 2*m → P u = F u (pick u) :=
    fun u hu => max_eq_right (add_nonneg (positive _ (mem u)) (circle_nonneg hu (bounds _ (mem u))))
  have lower : ∀ u, 0 ≤ u ∧ u ≤ 2*m → ∀ x ∈ vs, P u ≤ F u x := by
    intro u hu
    rw [eq u hu]
    exact (Classical.choose_spec (list_minimum (F u) vs e)).2
  have one : ∀ u v, 0 ≤ u ∧ u ≤ 2*m → 0 ≤ v ∧ v ≤ 2*m → P u - P v ≤ circleDist m u v := by
    intro u v hu hv
    have a := lower u hu _ (mem v)
    have b := eq v hv
    unfold F at a b
    linarith only [a, b, circle_tri hu (bounds _ (mem v)) hv]
  refine ⟨P, ?_, fun _ => le_max_left _ _, ?_⟩
  · intro x hx
    have lo := lower (t x) (bounds x hx) x hx
    have hi := eq (t x) (bounds x hx)
    unfold F at lo hi
    have zero : circleDist m (t x) (t x) = 0 := by
      rw [circleDist, sub_self, abs_zero, sub_zero, min_eq_left (by linarith only [hm])]
    rw [zero, add_zero] at lo
    apply le_antisymm lo
    linarith only [hi, (abs_le.mp (lip x hx _ (mem (t x)))).2]
  · intro u v hu hv
    rw [abs_le]
    have rev := one v u hv hu
    rw [circleDist, abs_sub_comm] at rev
    exact ⟨by unfold circleDist; linarith only [rev], one u v hu hv⟩

end
end K33e.Wheel.Theta
