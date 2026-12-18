import Entropy.Shannon

/-!
# Entropy and finite alphabets

An observation reconstructed from a symbol in a finite alphabet has
entropy at most the logarithm of the alphabet size. The uniform law
attains that bound for a lossless observation.
-/
noncomputable section
open scoped Classical

namespace PaperTools

variable {Ω α : Type} [Fintype Ω] [Fintype α] (μ : Law Ω)

include μ in
theorem Law.nonempty : Nonempty Ω := by
  by_contra h
  letI : IsEmpty Ω := ⟨fun x => h ⟨x⟩⟩
  have hn := μ.norm
  simp at hn

omit [Fintype α] in
/-- Every occupied fiber contributes exactly one, and an empty or null
fiber contributes zero. Only the upper bound is needed. -/
private theorem fiber_bound (f : Ω → α) (a : α) :
    (∑ x, if f x = a then μ.p x / mass μ (same f) x else 0) ≤ 1 := by
  by_cases h : ∃ w, f w = a
  · obtain ⟨w, rfl⟩ := h
    apply le_trans _ (div_self_le_one (mass μ (same f) w))
    conv_rhs =>
      rw [div_eq_mul_inv]
      lhs
      unfold mass
    rw [Finset.sum_mul]
    apply le_of_eq
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : f x = f w
    · have hi : same f w x := hx.symm
      rw [if_pos hx, if_pos hi, div_eq_mul_inv, mass_eq μ (same_equivalence f) hi]
    have hi : ¬same f w x := fun hf => hx hf.symm
    rw [if_neg hx, if_neg hi, zero_mul]
  · have hn : ∀ x, f x ≠ a := fun x hx => h ⟨x, hx⟩
    simp [hn]

theorem occupied_le_card (f : Ω → α) :
    (∑ x, μ.p x / mass μ (same f) x) ≤ (Fintype.card α : ℝ) := by
  calc
    _ = ∑ x, ∑ a : α, if f x = a then μ.p x / mass μ (same f) x else 0 := by simp
    _ = ∑ a : α, ∑ x, if f x = a then μ.p x / mass μ (same f) x else 0 :=
      Finset.sum_comm
    _ ≤ ∑ _ : α, (1 : ℝ) := Finset.sum_le_sum fun a _ => fiber_bound μ f a
    _ = _ := by simp

omit [Fintype α] in
private theorem pointwise (f : Ω → α) {c : ℝ} (hc : 0 < c) (x : Ω) :
    μ.p x * (-Real.log (mass μ (same f) x)) ≤ μ.p x * Real.log c +
      μ.p x / mass μ (same f) x * c⁻¹ - μ.p x := by
  rcases (μ.nonneg x).eq_or_lt with h | h
  · simp [← h]
  have hm := mass_pos μ (same_equivalence f) h
  have he := Real.log_le_sub_one_of_pos (inv_pos.mpr (mul_pos hm hc))
  rw [Real.log_inv, Real.log_mul hm.ne' hc.ne', mul_inv] at he
  rw [div_eq_mul_inv]
  linarith only [mul_le_mul_of_nonneg_left he h.le]

/-- A deterministic observation of a symbol in a finite alphabet cannot
exceed the bit capacity of the alphabet. -/
theorem H_le_card {R : Ω → Ω → Prop} (hR : Equivalence R)
    {α : Type} [Fintype α] (f : Ω → α) (hf : ∀ a b, f a = f b → R a b) :
    H μ R ≤ Real.log (Fintype.card α) / Real.log 2 := by
  have _ := hR
  letI : Nonempty α := μ.nonempty.map f
  have hc : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  apply le_trans (H_mono μ (same_equivalence f) hf)
  apply div_le_div_of_nonneg_right _ (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le
  apply le_trans (Finset.sum_le_sum (s := Finset.univ) (fun x _ => pointwise μ f hc x))
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
    ← Finset.sum_mul, μ.norm, one_mul]
  have h := mul_le_mul_of_nonneg_right (occupied_le_card μ f) (inv_nonneg.mpr hc.le)
  rw [mul_inv_cancel₀ hc.ne'] at h
  linarith only [h]

/-- Equality case when every observation fiber has mass 1/n. -/
theorem H_uniform_mass {R : Ω → Ω → Prop} {n : ℝ}
    (h : ∀ x, mass μ R x = n⁻¹) : H μ R = Real.log n / Real.log 2 := by
  simp only [H, h, Real.log_inv, neg_neg, ← Finset.sum_mul, μ.norm, one_mul]

def uniform (Ω : Type) [Fintype Ω] [Nonempty Ω] : Law Ω where
  p _ := (Fintype.card Ω : ℝ)⁻¹
  nonneg _ := inv_nonneg.mpr (Nat.cast_nonneg _)
  norm := by
    have hp : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
    simp [Finset.sum_const, nsmul_eq_mul, hp.ne']

theorem H_uniform [Nonempty Ω] :
    H (uniform Ω) Eq = Real.log (Fintype.card Ω) / Real.log 2 := by
  apply H_uniform_mass
  intro x
  simp [mass, uniform]

omit [Fintype α] in
theorem entropy_uniform_of_injective [Nonempty Ω] {f : Ω → α}
    (h : Function.Injective f) :
    entropy (uniform Ω) f = Real.log (Fintype.card Ω) / Real.log 2 := by
  exact (H_congr (uniform Ω) (R := same f) (S := Eq) (fun _ _ => h.eq_iff)).trans H_uniform

theorem bit_alphabet_size (n : ℕ) :
    Real.log (Fintype.card (Fin n → Bool)) / Real.log 2 = (n : ℝ) := by
  have hp := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat,
    Real.log_pow, mul_div_cancel_right₀ _ hp.ne']

theorem H_le_bits {R : Ω → Ω → Prop} (hR : Equivalence R) {n : ℕ}
    (f : Ω → Fin n → Bool) (hf : ∀ a b, f a = f b → R a b) :
    H μ R ≤ (n : ℝ) :=
  (H_le_card μ hR f hf).trans_eq (bit_alphabet_size n)

theorem H_uniform_bits (n : ℕ) : H (uniform (Fin n → Bool)) Eq = (n : ℝ) :=
  H_uniform.trans (bit_alphabet_size n)

end PaperTools
end
