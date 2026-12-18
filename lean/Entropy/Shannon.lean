import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Finite Shannon entropy in bits

An observation is represented by the equivalence relation “has the same
value”.  A tuple is the intersection of the equivalence relations of its
coordinates. The entropy is computed over the original sample space, so
the alphabets of the observations do not require enumeration.

The proof of diminishing conditional entropy uses the elementary logarithm
bound and a finite double-counting argument. No positivity hypothesis on
individual atoms or on all fibers is required.
-/

noncomputable section
open scoped Classical

namespace PaperTools

structure Law (Ω : Type) [Fintype Ω] where
  p : Ω → ℝ
  nonneg : ∀ x, 0 ≤ p x
  norm : ∑ x, p x = 1

variable {Ω : Type} [Fintype Ω]

abbrev same {α : Type} (X : Ω → α) : Ω → Ω → Prop :=
  fun x y => X x = X y

omit [Fintype Ω] in
theorem same_equivalence {α : Type} (X : Ω → α) : Equivalence (same X) :=
  ⟨fun _ => rfl, fun h => Eq.symm h, fun h g => Eq.trans h g⟩

variable (μ : Law Ω)

/-- The probability of the fiber of the observation at sample x. -/
def mass (R : Ω → Ω → Prop) (x : Ω) : ℝ :=
  ∑ y, if R x y then μ.p y else 0

/-- Finite Shannon entropy of an observation, in bits. Null atoms contribute zero. -/
def H (R : Ω → Ω → Prop) : ℝ :=
  (∑ x, μ.p x * (-Real.log (mass μ R x))) / Real.log 2

abbrev entropy {α : Type} (X : Ω → α) := H μ (same X)

variable {R S : Ω → Ω → Prop}

theorem mass_nonneg (R : Ω → Ω → Prop) (x : Ω) : 0 ≤ mass μ R x := by
  apply Finset.sum_nonneg
  intro y _
  split
  · exact μ.nonneg y
  · exact le_rfl

theorem mass_pos (hR : Equivalence R) {x : Ω} (hx : 0 < μ.p x) :
    0 < mass μ R x := by
  have := Finset.single_le_sum
    (f := fun y => if R x y then μ.p y else (0 : ℝ))
    (s := Finset.univ)
    (by
      intro y _
      dsimp only
      split
      · exact μ.nonneg y
      · exact le_rfl)
    (Finset.mem_univ x)
  simp only [if_pos (hR.refl x)] at this
  exact hx.trans_le this

theorem mass_eq (hR : Equivalence R) {x y : Ω} (h : R x y) :
    mass μ R x = mass μ R y := by
  apply Finset.sum_congr rfl
  intro z _
  have hiff : R x z ↔ R y z := ⟨hR.trans (hR.symm h), hR.trans h⟩
  simp only [hiff]

theorem H_zero : H μ (fun _ _ => True) = 0 := by
  simp [H, mass, μ.norm]

theorem H_congr (h : ∀ x y, R x y ↔ S x y) : H μ R = H μ S :=
  congrArg (H μ) (funext fun x => funext fun y => propext (h x y))

theorem H_mono (hS : Equivalence S) (h : ∀ x y, S x y → R x y) : H μ R ≤ H μ S := by
  apply div_le_div_of_nonneg_right _ (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le
  apply Finset.sum_le_sum
  intro x _
  rcases (μ.nonneg x).eq_or_lt with heq | hpos
  · simp only [← heq, zero_mul, le_refl]
  apply mul_le_mul_of_nonneg_left _ hpos.le
  apply neg_le_neg
  apply Real.log_le_log (mass_pos μ hS hpos)
  apply Finset.sum_le_sum
  intro y _
  by_cases hs : S x y
  · simp only [if_pos hs, if_pos (h x y hs), le_refl]
  rw [if_neg hs]
  split
  · exact μ.nonneg y
  · exact le_rfl

omit [Fintype Ω] in
theorem inter_equivalence (hR : Equivalence R) (hS : Equivalence S) :
    Equivalence (fun a b => R a b ∧ S a b) :=
  ⟨fun x => ⟨hR.refl x, hS.refl x⟩, fun h => ⟨hR.symm h.1, hS.symm h.2⟩,
    fun h k => ⟨hR.trans h.1 k.1, hS.trans h.2 k.2⟩⟩

variable {A B D : Ω → Ω → Prop}

private abbrev meet (A B : Ω → Ω → Prop) (x y : Ω) := A x y ∧ B x y

/-- A pair of fibers intersects in at most one joint fiber. Dividing by
the joint mass therefore assigns that intersection weight at most one. -/
private theorem intersection_bound (ha : Equivalence A) (hb : Equivalence B)
    (hd : Equivalence D) (ad : ∀ x y, A x y → D x y) (bd : ∀ x y, B x y → D x y)
    (y z : Ω) :
    (∑ x, if A x y ∧ B x z then μ.p x / mass μ (meet A B) x else 0) ≤
      if D y z then (1 : ℝ) else 0 := by
  by_cases h : ∃ w, A w y ∧ B w z
  · obtain ⟨w, aw, bw⟩ := h
    rw [if_pos (hd.trans (hd.symm (ad _ _ aw)) (bd _ _ bw))]
    apply le_trans _ (div_self_le_one (mass μ (meet A B) w))
    conv_rhs =>
      rw [div_eq_mul_inv]
      lhs
      unfold mass
    rw [Finset.sum_mul]
    apply le_of_eq
    apply Finset.sum_congr rfl
    intro x _
    have eqv : A x y ∧ B x z ↔ meet A B w x :=
      ⟨fun hx => ⟨ha.trans aw (ha.symm hx.1), hb.trans bw (hb.symm hx.2)⟩,
       fun hx => ⟨ha.trans (ha.symm hx.1) aw, hb.trans (hb.symm hx.2) bw⟩⟩
    by_cases hx : A x y ∧ B x z
    · rw [if_pos hx, if_pos (eqv.mp hx), div_eq_mul_inv]
      have hc : Equivalence (meet A B) := inter_equivalence ha hb
      rw [mass_eq μ hc (eqv.mp hx)]
    rw [if_neg hx, if_neg (mt eqv.mpr hx), zero_mul]
  · have hh : ∀ x, ¬(A x y ∧ B x z) := fun x hx => h ⟨x, hx⟩
    simp only [if_neg (hh _), Finset.sum_const_zero]
    split <;> norm_num

private def term (A B D : Ω → Ω → Prop) (x y z : Ω) : ℝ :=
  μ.p y * (μ.p z * (if A x y ∧ B x z then μ.p x / mass μ (meet A B) x else 0)) /
    mass μ D y

private theorem expand_product (s t : Ω → ℝ) (p c d : ℝ) :
    p * ((∑ y, s y) * (∑ z, t z) / (c * d)) =
      ∑ y, ∑ z, s y * (t z * (p / c)) / d := by
  simp only [div_eq_mul_inv, ← Finset.mul_sum, ← Finset.sum_mul]
  ring

private theorem term_expand (A B : Ω → Ω → Prop)
    (hd : Equivalence D) (ad : ∀ x y, A x y → D x y) (x : Ω) :
    μ.p x * (mass μ A x * mass μ B x / (mass μ (meet A B) x * mass μ D x)) =
      ∑ y, ∑ z, term μ A B D x y z := by
  erw [expand_product (fun y => if A x y then μ.p y else 0)
                     (fun z => if B x z then μ.p z else 0)
                     (μ.p x) (mass μ (meet A B) x) (mass μ D x)]
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro z _
  by_cases h : A x y
  · rw [mass_eq μ hd (ad x y h)]
    by_cases j : B x z <;> simp [term, h, j]
  simp [term, h]

private theorem term_bound (ha : Equivalence A) (hb : Equivalence B)
    (hd : Equivalence D) (ad : ∀ x y, A x y → D x y) (bd : ∀ x y, B x y → D x y)
    (y : Ω) : (∑ z, ∑ x, term μ A B D x y z) ≤ μ.p y := by
  simp only [term, div_eq_mul_inv, ← Finset.sum_mul, ← Finset.mul_sum]
  have hsum : (∑ z, μ.p z * (∑ x,
      if A x y ∧ B x z then μ.p x * (mass μ (meet A B) x)⁻¹ else 0)) ≤ mass μ D y := by
    apply Finset.sum_le_sum
    intro z _
    have hp := mul_le_mul_of_nonneg_left (intersection_bound μ ha hb hd ad bd y z) (μ.nonneg z)
    rw [mul_ite, mul_one, mul_zero] at hp
    simpa only [div_eq_mul_inv] using hp
  rw [mul_assoc]
  apply mul_le_of_le_one_right (μ.nonneg y)
  rw [← div_eq_mul_inv]
  exact div_le_one_of_le₀ hsum (mass_nonneg μ D y)

/-- The likelihood ratio is subnormalized, including when some joint
fibers are absent from the support. -/
private theorem ratio_sum (ha : Equivalence A) (hb : Equivalence B)
    (hd : Equivalence D) (ad : ∀ x y, A x y → D x y) (bd : ∀ x y, B x y → D x y) :
    (∑ x, μ.p x * (mass μ A x * mass μ B x / (mass μ (meet A B) x * mass μ D x))) ≤
      ∑ x, μ.p x := by
  simp only [term_expand μ A B hd ad]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro y _
  rw [Finset.sum_comm]
  exact term_bound μ ha hb hd ad bd y

/-- Strong subadditivity for two refinements of a common observation. -/
theorem H_strong (ha : Equivalence A) (hb : Equivalence B)
    (hd : Equivalence D) (ad : ∀ x y, A x y → D x y) (bd : ∀ x y, B x y → D x y) :
    H μ (fun x y => A x y ∧ B x y) - H μ B ≤ H μ A - H μ D := by
  change H μ (meet A B) - H μ B ≤ H μ A - H μ D
  unfold H
  rw [← sub_div, ← sub_div]
  apply div_le_div_of_nonneg_right _ (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le
  apply sub_nonpos.mp
  apply le_trans _ (sub_nonpos.mpr (ratio_sum μ ha hb hd ad bd))
  simp only [← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro x _
  rcases (μ.nonneg x).eq_or_lt with heq | hpos
  · simp only [← heq, zero_mul, sub_zero, le_refl]
  have pa := mass_pos μ ha hpos
  have pb := mass_pos μ hb hpos
  have pc := mass_pos μ (show Equivalence (meet A B) from inter_equivalence ha hb) hpos
  have pd := mass_pos μ hd hpos
  have h := Real.log_le_sub_one_of_pos (div_pos (mul_pos pa pb) (mul_pos pc pd))
  rw [Real.log_div (mul_pos pa pb).ne' (mul_pos pc pd).ne',
      Real.log_mul pa.ne' pb.ne', Real.log_mul pc.ne' pd.ne'] at h
  linarith only [mul_le_mul_of_nonneg_left h hpos.le]

/-- Conditioning on an additional observation can only reduce entropy. -/
theorem H_diminish {X Z W : Ω → Ω → Prop}
    (hx : Equivalence X) (hz : Equivalence Z) (hw : Equivalence W) :
    H μ (fun a b => X a b ∧ (Z a b ∧ W a b)) - H μ (fun a b => Z a b ∧ W a b) ≤
      H μ (fun a b => X a b ∧ Z a b) - H μ Z := by
  have eq := H_congr μ (R := fun a b => X a b ∧ (Z a b ∧ W a b))
      (S := fun a b => (X a b ∧ Z a b) ∧ (Z a b ∧ W a b))
      (fun _ _ => ⟨fun h => ⟨⟨h.1,h.2.1⟩,h.2⟩, fun h => ⟨h.1.1,h.2⟩⟩)
  rw [eq]
  exact H_strong μ (inter_equivalence hx hz) (inter_equivalence hz hw) hz
    (fun _ _ h => h.2) (fun _ _ h => h.1)

end PaperTools

end
