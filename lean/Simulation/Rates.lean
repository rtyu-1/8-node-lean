import Entropy.Shannon

/-!
# Two finite parameter choices for side-information coding

The color count leaves half the rate slack for the tail estimate. The
number of trials is chosen from a positive lower bound on the score
increase while the requested threshold has not been reached.
-/
noncomputable section
namespace PaperTools.Feedback
open Filter

theorem colors (r d e : ℝ) (hr : 0 ≤ r) (hd : 0 < d) (he : 0 < e) :
    ∀ᶠ n : ℕ in atTop, ∃ B : ℕ, 0 < B ∧
      Real.log B / Real.log 2 ≤ (n : ℝ) * (r+d) ∧
      Real.exp ((n : ℝ) * ((r+d/2) * Real.log 2)) / (B : ℝ) ≤ e := by
  have hl := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hy := mul_pos (half_pos hd) hl
  obtain ⟨N,hN⟩ := exists_nat_gt ((1/e) / (d/2 * Real.log 2))
  apply eventually_atTop.2
  refine ⟨N,?_⟩
  intro n hn
  let x := (n : ℝ) * ((r+d/2) * Real.log 2)
  let y := (n : ℝ) * (d/2 * Real.log 2)
  have hxy : x + y = (n : ℝ) * (r+d) * Real.log 2 := by
    unfold x y
    ring
  have hnx : 0 ≤ x :=
    mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (add_nonneg hr (half_pos hd).le) hl.le)
  have hny : 1/e ≤ y :=
    (div_le_iff₀ hy).mp (hN.le.trans (Nat.cast_le.mpr hn))
  let B := ⌈Real.exp x / e⌉₊
  have lo : Real.exp x / e ≤ (B : ℝ) := Nat.le_ceil _
  have pos : 0 < (B : ℝ) := (div_pos (Real.exp_pos x) he).trans_le lo
  refine ⟨B,Nat.cast_pos.mp pos,?_,?_⟩
  · rw [div_le_iff₀ hl,Real.log_le_iff_le_exp pos,← hxy,Real.exp_add]
    have hi : (B : ℝ) < Real.exp x / e + 1 :=
      Nat.ceil_lt_add_one (div_pos (Real.exp_pos x) he).le
    have large : 1 ≤ Real.exp x := (Real.one_le_exp_iff).mpr hnx
    apply le_trans hi.le
    calc
      Real.exp x / e + 1 ≤ Real.exp x / e + Real.exp x := add_le_add le_rfl large
      _ = Real.exp x * (1/e + 1) := by rw [mul_add,mul_one,mul_one_div]
      _ ≤ Real.exp x * Real.exp y :=
        mul_le_mul_of_nonneg_left
          ((add_le_add_right hny 1).trans (Real.add_one_le_exp y)) (Real.exp_pos x).le
  · rw [div_le_iff₀ pos,mul_comm e]
    exact (div_le_iff₀ he).mp lo

theorem score_exists (score : ℝ → ℝ → ℕ → ℝ)
    (zero : ∀ a c, score a c 0 = 0)
    (succ : ∀ a c k, score a c (k+1) = a + max 0 (1-a-c) * score a c k)
    (a c e : ℝ) (ha : 0 < a) (hc : 0 ≤ c) (he : 0 < e)
    (small : c ≤ a * e) : ∃ k, 1 - 2 * e ≤ score a c k := by
  by_contra bad
  have low (k : ℕ) : score a c k < 1 - 2 * e :=
    lt_of_not_ge (fun h => bad ⟨k,h⟩)
  have pos := mul_pos ha he
  have growth (k : ℕ) : (k : ℝ) * (a * e) ≤ score a c k := by
    induction k with
    | zero => simp [zero]
    | succ k ih =>
      have sn := (mul_nonneg (Nat.cast_nonneg _) pos.le).trans ih
      have lowA := mul_le_mul_of_nonneg_left (low k).le ha.le
      have lowC := mul_le_mul_of_nonneg_left
        (show score a c k ≤ 1 by linarith only [low k,he]) hc
      have min := mul_le_mul_of_nonneg_right (le_max_right 0 (1-a-c)) sn
      rw [Nat.cast_succ,succ]
      linarith only [lowA,lowC,min,small,ih]
  obtain ⟨k,hk⟩ := exists_nat_gt ((1 - 2 * e) / (a * e))
  exact (not_lt.mpr (growth k)) ((low k).trans ((div_lt_iff₀ pos).mp hk))

#print axioms colors
#print axioms score_exists
end PaperTools.Feedback
