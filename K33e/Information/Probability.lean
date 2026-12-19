import K33e.Information.Law

/-!
# Diminishing conditional entropy on a finite sample space

For any prediction rule giving weight `q a` to the realized symbol, the
conditional entropy is at most the expected negative logarithm of that weight,
provided the weights sum to at most one on each conditioning cell. We express
the cell sums as expectations by dividing by the probability of each cell.
-/

noncomputable section

namespace K33e.Probability.Law

open scoped Classical
open Real (log)

variable {Ω A : Type} [Fintype Ω] (D : Law Ω)

/-- A subset of one observation cell contributes at most one to a sum
weighted by reciprocal cell probability. -/
theorem one_cell (U : Setoid Ω) (P : Ω → Prop) [DecidablePred P]
    (h : ∀ a b, P a → P b → U.r a b) :
    D.expect (fun a => if P a then 1 / D.mass U a else 0) ≤ 1 := by
  by_cases hp : ∃ b, P b
  · obtain ⟨b, hb⟩ := hp
    calc
      _ ≤ D.expect (fun a => (if U.r b a then 1 else 0) / D.mass U b) := by
        apply D.expect_mono
        intro a
        by_cases ha : P a
        · have he := h b a hb ha
          rw [if_pos ha, if_pos he, D.mass_eq U he]
        · rw [if_neg ha]
          exact div_nonneg (by split <;> simp) (D.mass_pos U b).le
      _ = 1 := by
        rw [D.expect_div]
        exact div_self (D.mass_pos U b).ne'
  · simpa only [if_neg (not_exists.mp hp _), D.expect_const] using (zero_le_one : (0 : ℝ) ≤ 1)

/-- Cross-entropy bound, with the predicted weights normalized separately
on every observed value of the side information `Z`. -/
theorem conditional_bound (U Z : Setoid Ω) (q : Ω → ℝ) (hq : ∀ a, 0 < q a)
    (hsum : ∀ b, D.expect (fun a => if Z.r a b then q a / D.mass U a else 0) ≤ 1) :
    D.entropy U - D.entropy Z ≤ D.expect (fun a => -log (q a)) / log 2 := by
  let r (a : Ω) := D.mass Z a * (q a / D.mass U a)
  have hr : D.expect r ≤ 1 := by
    calc
      _ = D.expect (fun a => D.expect (fun b => if Z.r a b then q a / D.mass U a else 0)) := by
        apply D.expect_congr
        intro a
        unfold r mass
        rw [← D.expect_mul]
        apply D.expect_congr
        intro b
        split <;> simp
      _ ≤ 1 := by
        rw [D.expect_swap (fun a b => if Z.r a b then q a / D.mass U a else 0)]
        exact D.expect_le hsum
  rw [entropy, entropy, ← sub_div, div_le_div_iff_of_pos_right log_two_pos, ← sub_nonpos,
    ← D.expect_sub, ← D.expect_sub]
  refine le_trans (b := D.expect (fun a => r a - 1)) (D.expect_mono ?_) ?_
  · intro a
    have hz := D.mass_pos Z a
    have hu := D.mass_pos U a
    have hl := Real.log_le_sub_one_of_pos (show 0 < r a from mul_pos hz (div_pos (hq a) hu))
    unfold r at *
    rw [Real.log_mul hz.ne' (div_pos (hq a) hu).ne', Real.log_div (hq a).ne' hu.ne'] at hl
    linarith only [hl]
  · rw [D.expect_sub, D.expect_const]
    exact sub_nonpos.mpr hr

/-- Predictions based on coarser information `Y` are still valid when
conditioning on `Z`. The two cell counts are taken on the same law. -/
private theorem coarser_predictor (X Y Z : Setoid Ω) (h : ∀ a b, Z.r a b → Y.r a b)
    (b : Ω) : D.expect (fun a => if Z.r a b then
        (D.mass (pair X Y) a / D.mass Y a) / D.mass (pair X Z) a else 0) ≤ 1 := by
  let U := pair X Z
  let V := pair X Y
  let F (a c : Ω) := if Z.r a b ∧ V.r a c then 1 / D.mass U a else 0
  have hF (c : Ω) : D.expect (fun a => F a c) ≤ if Y.r b c then 1 else 0 := by
    by_cases hy : Y.r b c
    · rw [if_pos hy]
      apply D.one_cell U (fun a => Z.r a b ∧ V.r a c)
      intro a d ha hd
      exact ⟨X.iseqv.trans ha.2.1 (X.iseqv.symm hd.2.1),
        Z.iseqv.trans ha.1 (Z.iseqv.symm hd.1)⟩
    · rw [if_neg hy]
      apply D.expect_le
      intro a
      have hc : ¬ (Z.r a b ∧ V.r a c) :=
        fun ha => hy (Y.iseqv.trans (Y.iseqv.symm (h a b ha.1)) ha.2.2)
      simp only [F, if_neg hc, le_refl]
  calc
    _ = D.expect (fun a => D.expect (F a) / D.mass Y b) := by
      apply D.expect_congr
      intro a
      by_cases hz : Z.r a b
      · rw [if_pos hz, D.mass_eq Y (h a b hz), div_right_comm]
        congr 1
        change D.mass V a / D.mass U a = D.expect (F a)
        unfold mass
        rw [← D.expect_div]
        apply D.expect_congr
        intro c
        by_cases hc : V.r a c <;> simp [F, hz, hc, mass]
      · simp [hz, F, D.expect_const]
    _ ≤ 1 := by
      rw [D.expect_div, D.expect_swap F, div_le_iff₀ (D.mass_pos Y b), one_mul]
      exact D.expect_mono hF

theorem diminishing (X Y Z : Setoid Ω) (h : ∀ a b, Z.r a b → Y.r a b) :
    D.entropy (pair X Z) - D.entropy Z ≤ D.entropy (pair X Y) - D.entropy Y := by
  refine (D.conditional_bound (pair X Z) Z (fun a => D.mass (pair X Y) a / D.mass Y a)
    (fun a => div_pos (D.mass_pos _ _) (D.mass_pos _ _)) (D.coarser_predictor X Y Z h)).trans_eq ?_
  rw [entropy, entropy, ← sub_div, ← D.expect_sub]
  congr 1
  apply D.expect_congr
  intro a
  rw [Real.log_div (D.mass_pos _ _).ne' (D.mass_pos _ _).ne']
  ring

theorem inc_eq (X : A → Setoid Ω) (x : A) (S : A → Prop) :
    Protocol.inc (D.H X) x S = D.entropy (pair (X x) (view X S)) - D.entropy (view X S) := by
  unfold Protocol.inc H
  rw [view_insert]

/-- The two information inequalities used by the causal protocol proof. -/
theorem shannon (X : A → Setoid Ω) : Protocol.Shannon (D.H X) where
  mono _ _ h := D.entropy_mono (fun _ _ ht i hi => ht i (h i hi))
  dimin x S T h := by
    rw [D.inc_eq, D.inc_eq]
    exact D.diminishing (X x) (view X S) (view X T) (fun _ _ ht i hi => ht i (h i hi))

end K33e.Probability.Law
