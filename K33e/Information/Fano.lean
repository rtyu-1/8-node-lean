import K33e.Information.Probability

/-!
# Alphabet bounds and Fano's inequality

An observation admits an encoding into `Fin n` if equal codewords imply
equal observations. On the decoding success event, the receiver's view
already distinguishes the observation. Predict the successful value with
weight one half and split the other half among all possible values.
-/

noncomputable section

namespace K33e.Probability.Law

open scoped Classical
open Real (log)

variable {Ω A : Type} [Fintype Ω] (D : Law Ω)

/-- Probability of a decoding error. The success predicate may refer to
the whole block or to a single session. -/
def error (good : Ω → Prop) : ℝ := D.expect (fun a => if good a then 0 else 1)

theorem error_nonneg (good : Ω → Prop) : 0 ≤ D.error good := by
  refine (D.expect_const 0).symm.le.trans (D.expect_mono ?_)
  intro a
  split <;> simp

theorem error_le_one (good : Ω → Prop) : D.error good ≤ 1 := by
  apply D.expect_le
  intro a
  split <;> simp

theorem expect_sum {I : Type} [Fintype I] (F : I → Ω → ℝ) :
    D.expect (fun a => ∑ i, F i a) = ∑ i, D.expect (F i) := by
  simp only [expect, Finset.mul_sum]
  rw [Finset.sum_comm]

/-- For each fixed view there are at most `n` distinct values to predict. -/
private theorem uniform_predictor (X Z : Setoid Ω) (n : ℕ) (hn : 0 < n)
    (f : Ω → Fin n) (h : ∀ a b, f a = f b → X.r a b) (b : Ω) :
    D.expect (fun a => if Z.r a b then (1 / n) / D.mass (pair X Z) a else 0) ≤ 1 := by
  let U := pair X Z
  let F (i : Fin n) (a : Ω) := if Z.r a b ∧ f a = i then 1 / D.mass U a else 0
  have count (i : Fin n) : D.expect (F i) ≤ 1 := by
    apply D.one_cell U (fun a => Z.r a b ∧ f a = i)
    intro a c ha hc
    exact ⟨h a c (ha.2.trans hc.2.symm), Z.iseqv.trans ha.1 (Z.iseqv.symm hc.1)⟩
  calc
    _ = D.expect (fun a => (∑ i, F i a) / n) := by
      apply D.expect_congr
      intro a
      by_cases hz : Z.r a b
      · have he : ∑ i, F i a = 1 / D.mass U a := by simp [F, hz]
        rw [if_pos hz, he, div_right_comm]
      · simp [F, hz]
    _ ≤ 1 := by
      rw [D.expect_div, D.expect_sum, div_le_iff₀ (by exact_mod_cast hn : (0 : ℝ) < n), one_mul]
      refine (Finset.sum_le_sum (fun i _ => count i)).trans_eq ?_
      simp

theorem inc_le_log (X : A → Setoid Ω) (x : A) (S : A → Prop) (n : ℕ) (hn : 0 < n)
    (f : Ω → Fin n) (h : ∀ a b, f a = f b → (X x).r a b) :
    Protocol.inc (D.H X) x S ≤ log n / log 2 := by
  rw [D.inc_eq]
  refine (D.conditional_bound _ _ (fun _ => 1 / n) (fun _ => by positivity)
    (D.uniform_predictor _ _ n hn f h)).trans_eq ?_
  rw [D.expect_const, one_div, Real.log_inv, neg_neg]

private theorem decoder_predictor (X Z : Setoid Ω) (n : ℕ) (hn : 0 < n)
    (f : Ω → Fin n) (h : ∀ a b, f a = f b → X.r a b) (good : Ω → Prop)
    (hgood : ∀ a b, good a → good b → Z.r a b → X.r a b) (b : Ω) :
    D.expect (fun a => if Z.r a b then
        (if good a then (1 : ℝ) / 2 else 1 / (2 * (n : ℝ))) / D.mass (pair X Z) a else 0) ≤ 1 := by
  let U := pair X Z
  let known (a : Ω) := if Z.r a b ∧ good a then 1 / D.mass U a else 0
  let allCodes (a : Ω) := if Z.r a b then (1 / n) / D.mass U a else 0
  have hk : D.expect known ≤ 1 := by
    apply D.one_cell U (fun a => Z.r a b ∧ good a)
    intro a c ha hc
    have hz := Z.iseqv.trans ha.1 (Z.iseqv.symm hc.1)
    exact ⟨hgood a c ha.2 hc.2 hz, hz⟩
  have ha : D.expect allCodes ≤ 1 := D.uniform_predictor X Z n hn f h b
  calc
    _ ≤ D.expect (fun a => known a / 2 + allCodes a / 2) := by
      apply D.expect_mono
      intro a
      by_cases hz : Z.r a b
      · rw [if_pos hz]
        unfold known allCodes
        rw [if_pos hz]
        by_cases hg : good a
        · rw [if_pos hg, if_pos (And.intro hz hg), div_right_comm]
          exact le_add_of_nonneg_right (div_nonneg
            (div_nonneg (by positivity) (D.mass_pos U a).le) (by norm_num))
        · rw [if_neg hg, if_neg (fun hs => hg hs.2)]
          change 1 / (2 * (n : ℝ)) / D.mass U a ≤ 0 / 2 + 1 / n / D.mass U a / 2
          rw [zero_div, zero_add, ← div_div, div_right_comm 1, div_right_comm ((1 : ℝ) / n)]
      · simp [known, allCodes, hz]
    _ ≤ 1 := by
      rw [D.expect_add, D.expect_div, D.expect_div]
      linarith only [hk, ha]

/-- Fano's estimate in bits, in the form needed after division by block length. -/
theorem fano (X : A → Setoid Ω) (x : A) (S : A → Prop) (n : ℕ) (hn : 0 < n)
    (f : Ω → Fin n) (h : ∀ a b, f a = f b → (X x).r a b) (good : Ω → Prop)
    (hgood : ∀ a b, good a → good b → (view X S).r a b → (X x).r a b) :
    Protocol.inc (D.H X) x S ≤ 1 + D.error good * (log n / log 2) := by
  let q (a : Ω) : ℝ := if good a then 1 / 2 else 1 / (2 * n)
  rw [D.inc_eq]
  refine (D.conditional_bound _ _ q (by intro a; unfold q; split <;> positivity)
    (D.decoder_predictor _ _ n hn f h good hgood)).trans_eq ?_
  have he (a : Ω) : -log (q a) = log 2 + (if good a then 0 else 1) * log n := by
    by_cases hg : good a
    · simp [q, hg, Real.log_inv]
    · simp only [q, if_neg hg, one_mul, one_div, Real.log_inv, neg_neg, Real.log_mul (by norm_num : (2 : ℝ) ≠ 0)
        (by positivity : (n : ℝ) ≠ 0)]
  simp only [he, D.expect_add, D.expect_const, D.expect_mul, add_div, div_self log_two_pos.ne',
    mul_div_assoc, error]

end K33e.Probability.Law
