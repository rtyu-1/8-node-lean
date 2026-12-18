import Simulation.Typical
import Entropy.Alphabet

/-!
# Extracting a low-error subalphabet of an iid source

The tolerance for atypical words and for errors above the target is
one quarter each. Every word retained has positive probability and
satisfies the error target individually. The threshold on block length
is uniform in the choice of the error function.
-/

noncomputable section
open scoped Classical
namespace PaperTools.Feedback

variable {A : Type} [Fintype A]

private theorem log_identity (μ : Law A) :
    (∑ a, μ.p a * Real.log (μ.p a)) = -(entropy μ id) * Real.log 2 := by
  have hm (a : A) : mass μ (same id) a = μ.p a := by simp [mass, same]
  have hl := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  unfold entropy H
  simp only [hm, mul_neg, Finset.sum_neg_distrib, neg_div, neg_neg, div_mul_cancel₀ _ hl.ne']

private theorem word_bound (μ : Law A) {n : ℕ} {a : Fin n → A} {c : ℝ}
    (h : (∑ i, Real.log (μ.p (a i))) ≤ c) :
    (iid μ n).p a ≤ Real.exp c := by
  apply le_trans _ (Real.exp_le_exp.mpr h)
  rw [Real.exp_sum]
  change (∏ i, μ.p (a i)) ≤ _
  apply Finset.prod_le_prod (fun i _ => μ.nonneg (a i))
  intro i _
  rcases (μ.nonneg (a i)).eq_or_lt with hi | hi
  · exact hi.ge.trans (Real.exp_pos _).le
  · exact (Real.exp_log hi).symm.le

private theorem keep_mass {e c : ℝ} (he : 0 < e) (ν : Law A) (scores f : A → ℝ)
    (cost : (∑ a, ν.p a * f a) ≤ e / 4)
    (nonneg : ∀ a, 0 ≤ f a)
    (out : (∑ a, if c < scores a then ν.p a else 0) ≤ 1/4) :
    (1 : ℝ) / 2 ≤ ∑ a ∈ Finset.univ.filter
      (fun a => 0 < ν.p a ∧ scores a ≤ c ∧ f a ≤ e), ν.p a := by
  have high : (∑ a, if e < f a then ν.p a else 0) ≤ (1 : ℝ)/4 := by
    apply le_of_mul_le_mul_right _ he
    rw [Finset.sum_mul]
    have heq : e / 4 = 1 / 4 * e := by ring
    apply le_trans _ (cost.trans_eq heq)
    apply Finset.sum_le_sum
    intro a _
    split
    · rename_i h
      exact mul_le_mul_of_nonneg_left h.le (ν.nonneg a)
    · rw [zero_mul]
      exact mul_nonneg (ν.nonneg a) (nonneg a)
  rw [Finset.sum_filter]
  have all : 1 ≤
      (∑ a, if 0 < ν.p a ∧ scores a ≤ c ∧ f a ≤ e then ν.p a else 0) +
      (∑ a, if c < scores a then ν.p a else 0) +
      (∑ a, if e < f a then ν.p a else 0) := by
    rw [← ν.norm, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro a _
    rcases (ν.nonneg a).eq_or_lt with ha | ha
    · simp [← ha]
    rcases le_or_gt (scores a) c with s | s
    · rcases le_or_gt (f a) e with r | r
      · simp [ha,s,r,not_lt_of_ge s,not_lt_of_ge r]
      · simp [not_le.mpr r,r,not_lt_of_ge s]
    · simp only [if_pos s, if_neg (show ¬(0 < ν.p a ∧ scores a ≤ c ∧ f a ≤ e) from fun h => (not_le.mpr s) h.2.1), zero_add]
      split
      · exact le_add_of_nonneg_right ha.le
      · exact le_add_of_nonneg_right le_rfl
  linarith only [all,high,out]

/-- Support-explicit version for decoding from boundary transcripts. -/
theorem extract_support (μ : Law A) (d e : ℝ) (hd : 0 < d) (he : 0 < e) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ f : (Fin n → A) → ℝ, (∀ a, 0 ≤ f a) →
      (∑ a, (iid μ n).p a * f a) ≤ e / 4 →
      ∃ D : Finset (Fin n → A), D.Nonempty ∧
        (n:ℝ) * (entropy μ id - d) ≤ Real.log D.card / Real.log 2 ∧
        ∀ a ∈ D, 0 < (iid μ n).p a ∧ f a ≤ e := by
  have hl := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  obtain ⟨N,hN⟩ := exists_nat_gt (1 / (d/2))
  have typ := typical μ (fun a => Real.log (μ.p a)) (d/2 * Real.log 2) (1/4)
    (mul_pos (half_pos hd) hl) (by norm_num)
  filter_upwards [typ, Filter.eventually_ge_atTop N] with n hn hn'
  intro f hf average
  have large : (1 : ℝ) ≤ (n : ℝ) * (d/2) :=
    (div_le_iff₀ (half_pos hd)).mp (hN.le.trans (Nat.cast_le.mpr hn'))
  let ν := iid μ n
  let score := fun a : Fin n → A => ∑ i, Real.log (μ.p (a i))
  let c := (n : ℝ) * ((∑ a, μ.p a * Real.log (μ.p a)) + d/2 * Real.log 2)
  let D := Finset.univ.filter (fun a => 0 < ν.p a ∧ score a ≤ c ∧ f a ≤ e)
  have massD : (1 : ℝ)/2 ≤ ∑ a ∈ D, ν.p a := keep_mass he ν score f average hf hn
  have hD : D.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.sum_empty] at massD
    norm_num at massD
  refine ⟨D,hD,?_,fun a ha =>
    ⟨(Finset.mem_filter.mp ha).2.1,(Finset.mem_filter.mp ha).2.2.2⟩⟩
  have size : (1 : ℝ)/2 ≤ (D.card : ℝ) * Real.exp c := by
    apply le_trans massD
    calc
      _ ≤ ∑ _a ∈ D, Real.exp c :=
        Finset.sum_le_sum fun a ha => word_bound μ (a := a) (Finset.mem_filter.mp ha).2.2.1
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  have card : (0 : ℝ) < D.card := Nat.cast_pos.mpr (Finset.card_pos.mpr hD)
  have b : (1 : ℝ) ≤ 2 * D.card * Real.exp c := by linarith only [size]
  have hlog := Real.log_le_log zero_lt_one b
  rw [Real.log_one,Real.log_mul (mul_pos zero_lt_two card).ne' (Real.exp_pos c).ne',
    Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) card.ne',Real.log_exp] at hlog
  unfold c at hlog
  rw [log_identity] at hlog
  rw [le_div_iff₀ hl]
  linarith only [hlog, mul_le_mul_of_nonneg_right large hl.le]

theorem extract (μ : Law A) (d e : ℝ) (hd : 0 < d) (he : 0 < e) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ f : (Fin n → A) → ℝ, (∀ a, 0 ≤ f a) →
      (∑ a, (iid μ n).p a * f a) ≤ e / 4 →
      ∃ D : Finset (Fin n → A), D.Nonempty ∧
        (n:ℝ) * (entropy μ id - d) ≤ Real.log D.card / Real.log 2 ∧ ∀ a ∈ D, f a ≤ e := by
  filter_upwards [extract_support μ d e hd he] with n hn
  intro f hf cost
  obtain ⟨D,ne,size,small⟩ := hn f hf cost
  exact ⟨D,ne,size,fun a ha => (small a ha).2⟩

#print axioms extract_support
#print axioms extract

end PaperTools.Feedback
end
