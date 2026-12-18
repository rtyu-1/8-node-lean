import Simulation.Threshold

/-!
# A finite common proposal for two channel tests

For row p(x), a proposal is accepted when its threshold falls below
the row entry. At the other endpoint the same proposal is read against
the truncated row C q(z). The test is coupled, not independently redrawn.
-/

noncomputable section
open scoped Classical

namespace PaperTools.Feedback

private theorem entry_le_one {Y : Type} [Fintype Y] (μ : Law Y) (y : Y) :
    μ.p y ≤ 1 := by
  apply le_trans _ μ.norm.le
  exact Finset.single_le_sum (fun i _ => μ.nonneg i) (Finset.mem_univ y)

private theorem split_by_candidate {T Y : Type} [Fintype T] [Fintype Y]
    (ν : Law T) (candidate : T → Y) (test : T → Prop) :
    (∑ t, if test t then ν.p t else 0) =
    ∑ y, ∑ t, if test t ∧ candidate t = y then ν.p t else 0 := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  by_cases h : test t <;> simp [h]

/-- Finite proposal alphabet, exact sender masses and bounded receiver mass.
Both tests use the same seed. The last clause guarantees agreement on
every proposal satisfying the likelihood-ratio bound. -/
theorem trials {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z] [Nonempty Y]
    (p : X → Law Y) (q : Z → Law Y) (C : ℝ) (hc : 0 ≤ C) :
    ∃ (T : Type) (_ : Fintype T) (ν : Law T) (candidate : T → Y)
      (accepts : X → T → Prop) (reads : Z → T → Prop),
      let a : ℝ := (Fintype.card Y : ℝ)⁻¹
      (∀ x y, (∑ t, if accepts x t ∧ candidate t = y then ν.p t else 0) = a * (p x).p y) ∧
      (∀ x, (∑ t, if accepts x t then ν.p t else 0) = a) ∧
      (∀ z, (∑ t, if reads z t then ν.p t else 0) ≤ a * C) ∧
      (∀ x z t, (p x).p (candidate t) ≤ C * (q z).p (candidate t) →
        accepts x t → reads z t) := by
  let a : ℝ := (Fintype.card Y : ℝ)⁻¹
  let rx : Z → Y → ℝ := fun z y => min 1 (C * (q z).p y)
  let s := Finset.univ.image (fun i : X × Y => (p i.1).p i.2) ∪
           Finset.univ.image (fun i : Z × Y => rx i.1 i.2)
  have bound : ∀ x ∈ s, 0 ≤ x ∧ x ≤ 1 := by
    intro x hx
    rcases Finset.mem_union.mp hx with hp | hq
    · obtain ⟨⟨u,y⟩,_,rfl⟩ := Finset.mem_image.mp hp
      exact ⟨(p u).nonneg y,entry_le_one (p u) y⟩
    · obtain ⟨⟨z,y⟩,_,rfl⟩ := Finset.mem_image.mp hq
      exact ⟨le_min zero_le_one (mul_nonneg hc ((q z).nonneg y)), min_le_left _ _⟩
  obtain ⟨T,inst,ν,candidate,u,hu,pair⟩ := pair_threshold Y s bound
  let accepts := fun (x : X) (t : T) => u t ≤ (p x).p (candidate t)
  let reads := fun (z : Z) (t : T) => u t ≤ rx z (candidate t)
  have row (f : Y → ℝ) (hf : ∀ y, f y ∈ s) (y : Y) :
      (∑ t, if u t ≤ f (candidate t) ∧ candidate t = y then ν.p t else 0) = a * f y := by
    calc
      _ = ∑ t, if candidate t = y ∧ u t ≤ f y then ν.p t else 0 := by
        apply Finset.sum_congr rfl
        intro t _
        by_cases h : candidate t = y <;> simp [h]
      _ = _ := by rw [pair y (f y) (hf y), div_eq_mul_inv, mul_comm]
  have send (x : X) (y : Y) :
      (∑ t, if accepts x t ∧ candidate t = y then ν.p t else 0) = a * (p x).p y :=
    row (p x).p (fun b => Finset.mem_union.mpr (Or.inl
      (Finset.mem_image.mpr ⟨(x,b),Finset.mem_univ _,rfl⟩))) y
  have receive (z : Z) (y : Y) :
      (∑ t, if reads z t ∧ candidate t = y then ν.p t else 0) = a * rx z y :=
    row (rx z) (fun b => Finset.mem_union.mpr (Or.inr
      (Finset.mem_image.mpr ⟨(z,b),Finset.mem_univ _,rfl⟩))) y
  refine ⟨T,inst,ν,candidate,accepts,reads,send,?_,?_,?_⟩
  · intro x
    rw [split_by_candidate ν candidate (accepts x)]
    simp only [send, ← Finset.mul_sum, (p x).norm, mul_one, a]
  · intro z
    rw [split_by_candidate ν candidate (reads z)]
    simp only [receive, ← Finset.mul_sum]
    have ha : 0 ≤ a := inv_nonneg.mpr (Nat.cast_nonneg _)
    apply mul_le_mul_of_nonneg_left _ ha
    calc
      _ ≤ ∑ y, C * (q z).p y := Finset.sum_le_sum fun _ _ => min_le_right _ _
      _ = _ := by rw [← Finset.mul_sum, (q z).norm, mul_one]
  · intro x z t ht hs
    exact le_min (hu t).2 (le_trans hs ht)

#print axioms trials

end PaperTools.Feedback
end
