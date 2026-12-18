import Simulation.Simulate

/-!
# Fixing the shared feedback seed against a bounded payoff

The payoff can include every operation downstream of a simulated
transmission. The simulator is used with the same seed at both ends.
We first average over that seed, then choose one fixed value working
for the entire input distribution.
-/

noncomputable section
open scoped Classical

namespace PaperTools.Feedback

private theorem seed_choice {T : Type} [Fintype T] (ν : Law T) (v : T → ℝ) :
    ∃ t, (∑ j, ν.p j * v j) ≤ v t := by
  have ne : (Finset.univ : Finset T).Nonempty := by
    by_contra h
    have u := Finset.not_nonempty_iff_eq_empty.mp h
    have n := ν.norm
    rw [u,Finset.sum_empty] at n
    exact zero_ne_one n
  obtain ⟨t,_,ht⟩ := Finset.exists_max_image Finset.univ v ne
  refine ⟨t,?_⟩
  calc
    _ ≤ ∑ j, ν.p j * v t :=
      Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (ht j hj) (ν.nonneg j)
    _ = _ := by rw [← Finset.sum_mul, ν.norm, one_mul]

private theorem point_cost (p h f e : ℝ) (hp : 0 ≤ p) (hh : 0 ≤ h)
    (hf : 0 ≤ f ∧ f ≤ 1) (he : 0 < e) (ok : Prop)
    (dom : ok → p * (1 - 2*e) ≤ h) :
    p * (f - 2*e - (if ok then 0 else 1)) ≤ h * f := by
  by_cases hit : ok
  · rw [if_pos hit, sub_zero]
    apply le_trans _ (mul_le_mul_of_nonneg_right (dom hit) hf.1)
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hp
    linarith only [mul_le_mul_of_nonneg_left hf.2 he.le]
  rw [if_neg hit]
  exact (mul_nonpos_of_nonneg_of_nonpos hp (by linarith only [he,hf.2])).trans
    (mul_nonneg hh hf.1)

/-- The bad event costs at most e. On the good event the agreement
mass costs at most another 2e. Both inputs must be available before the
transmission, and its true conditional law is supplied on that history. -/
theorem compare_payoff {Ω U X Z Y : Type} [Fintype Ω] [Fintype Y] {B : ℕ}
    (μ : Law Ω) (u : Ω → U) (x : U → X) (z : U → Z) (y : Ω → Y) (p : X → Law Y)
    (c : Simulator X Z Y B) (good : X → Z → Y → Prop) (e : ℝ) (he : 0 < e)
    (law : ∀ f : U → Y → ℝ, (∑ a, μ.p a * f (u a) (y a)) =
      ∑ a, μ.p a * ∑ b, (p (x (u a))).p b * f (u a) b)
    (bad : (∑ a, if good (x (u a)) (z (u a)) (y a) then 0 else μ.p a) ≤ e)
    (dom : ∀ a b y, good a b y → (p a).p y * (1-2*e) ≤ c.hit a b y)
    (f : U → Y → Y → ℝ) (hf : ∀ a b t, 0 ≤ f a b t ∧ f a b t ≤ 1) :
    ∃ s : c.S, (∑ a, μ.p a * f (u a) (y a) (y a)) - 3*e ≤
      ∑ a, μ.p a * f (u a) (c.enc (x (u a)) s).2
        (c.dec (z (u a)) s (c.enc (x (u a)) s).1) := by
  let pay (a : Ω) (s : c.S) := f (u a) (c.enc (x (u a)) s).2
    (c.dec (z (u a)) s (c.enc (x (u a)) s).1)
  let discounted (w : U) (b : Y) := f w b b - 2*e - (if good (x w) (z w) b then 0 else 1)
  have start : (∑ a, μ.p a * f (u a) (y a) (y a)) - 3*e ≤
      ∑ a, μ.p a * discounted (u a) (y a) := by
    simp only [discounted, mul_sub, mul_ite, mul_one, mul_zero,
      Finset.sum_sub_distrib, ← Finset.sum_mul, μ.norm, one_mul]
    linarith only [bad]
  have step (a : Ω) : (∑ b, (p (x (u a))).p b * discounted (u a) b) ≤
      ∑ s, c.seed.p s * pay a s := by
    apply le_trans _ (c.payoff (x (u a)) (z (u a)) (f (u a)) (fun b t => (hf _ b t).1))
    apply Finset.sum_le_sum
    intro b _
    exact point_cost _ _ _ e ((p (x (u a))).nonneg b) (c.hit_nonneg _ _ _) (hf _ b b)
      he _ (dom _ _ _)
  obtain ⟨s,hs⟩ := seed_choice c.seed (fun j => ∑ a, μ.p a * pay a j)
  refine ⟨s, le_trans start (le_trans ?_ hs)⟩
  rw [law discounted]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ (α := c.S))]
  apply Finset.sum_le_sum
  intro a _
  have h := mul_le_mul_of_nonneg_left (step a) (μ.nonneg a)
  rw [Finset.mul_sum, Finset.mul_sum] at h
  apply le_trans h
  apply Finset.sum_le_sum
  intro t _
  exact le_of_eq (mul_left_comm _ _ _)

#print axioms compare_payoff

end PaperTools.Feedback
end
