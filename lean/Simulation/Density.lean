import Entropy.Tensor
import Simulation.Typical

/-!
# Information density of a finite product channel

On the support of the input law, a product likelihood ratio is the
exponential of a sum of independent log likelihood ratios. A one-sided
weak law gives the required tail estimate. The target rate is in bits.
-/
noncomputable section

namespace PaperTools.Feedback

def words {X Y : Type} [Fintype Y] (p : X → Law Y) {n : ℕ} (v : Fin n → X) :=
  productLaw n (p ∘ v)

theorem density {Ω X Y Z : Type} [Fintype Ω] [Fintype Y]
    (μ : Law Ω) (x : Ω → X) (z : Ω → Z) (y : Ω → Y)
    (p : X → Law Y) (q : Z → Law Y)
    (hp : ∀ w, 0 < μ.p w → 0 < (p (x w)).p (y w))
    (hq : ∀ w, 0 < μ.p w → 0 < (q (z w)).p (y w))
    (r d e : ℝ) (hd : 0 < d) (he : 0 < e)
    (eq : (∑ w, μ.p w * (Real.log ((p (x w)).p (y w)) -
      Real.log ((q (z w)).p (y w)))) = r * Real.log 2) :
    ∀ᶠ n : ℕ in Filter.atTop,
      (∑ w : Fin n → Ω, if (words p (x ∘ w)).p (y ∘ w) ≤
        Real.exp ((n:ℝ) * ((r+d/2)*Real.log 2)) * (words q (z ∘ w)).p (y ∘ w)
        then 0 else (iid μ n).p w) ≤ e := by
  let f := fun a => Real.log ((p (x a)).p (y a)) - Real.log ((q (z a)).p (y a))
  have step := mul_pos (half_pos hd) (Real.log_pos (by norm_num : (1 : ℝ) < 2))
  apply (typical μ f _ _ step he).mono
  intro n hn
  apply le_trans _ hn
  apply Finset.sum_le_sum
  intro w _
  by_cases high : (n : ℝ) * ((∑ a, μ.p a * f a) + d / 2 * Real.log 2) < ∑ i, f (w i)
  · rw [if_pos high]
    split
    · exact (iid μ n).nonneg w
    · exact le_rfl
  rw [if_neg high]
  rcases ((iid μ n).nonneg w).eq_or_lt with null | pos
  · rw [← null,ite_self]
  have live (i : Fin n) : 0 < μ.p (w i) := by
    apply lt_of_le_of_ne (μ.nonneg _)
    intro zero
    exact pos.ne' (Finset.prod_eq_zero (Finset.mem_univ i) zero.symm)
  let P := fun i => (p (x (w i))).p (y (w i))
  let Q := fun i => (q (z (w i))).p (y (w i))
  have ph : ∀ i ∈ Finset.univ, 0 < P i := fun i _ => hp _ (live i)
  have qh : ∀ i ∈ Finset.univ, 0 < Q i := fun i _ => hq _ (live i)
  have hi : (∏ i, P i) ≤ Real.exp ((n : ℝ) * ((r+d/2)*Real.log 2)) * ∏ i, Q i := by
    apply (Real.log_le_log_iff (Finset.prod_pos ph)
      (mul_pos (Real.exp_pos _) (Finset.prod_pos qh))).mp
    rw [Real.log_mul (Real.exp_pos _).ne' (Finset.prod_pos qh).ne',
      Real.log_exp, Real.log_prod _ P (fun i h => (ph i h).ne'),
      Real.log_prod _ Q (fun i h => (qh i h).ne')]
    have avg := le_of_not_gt high
    change (∑ i, (Real.log (P i) - Real.log (Q i))) ≤
      (n : ℝ) * ((∑ a, μ.p a * f a) + d / 2 * Real.log 2) at avg
    have mean : (∑ a, μ.p a * f a) = r * Real.log 2 := eq
    rw [mean,Finset.sum_sub_distrib,← add_mul] at avg
    exact sub_le_iff_le_add.mp avg
  change (if (∏ i, P i) ≤ Real.exp ((n : ℝ) * ((r+d/2)*Real.log 2)) *
    ∏ i, Q i then 0 else (iid μ n).p w) ≤ 0
  rw [if_pos hi]

#print axioms density
end PaperTools.Feedback
