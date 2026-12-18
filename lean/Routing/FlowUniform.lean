import Entropy.Alphabet

/-!
# The uniform product model for independent finite alphabets

Exchange one coordinate with an independent copy and double count.
The other predicate may use any function of all the remaining coordinates.
-/
noncomputable section
open scoped Classical
open Finset
namespace PaperTools.Flow

variable {I : Type} [DecidableEq I] {D : I → Type}

private def exchange (i : I) :
    ((∀ j, D j) × D i) ≃ ((∀ j, D j) × D i) where
  toFun xy := (Function.update xy.1 i xy.2, xy.1 i)
  invFun xy := (Function.update xy.1 i xy.2, xy.1 i)
  left_inv := by intro xy; simp
  right_inv := by intro xy; simp

variable [Fintype I] [∀ i, Fintype (D i)] [∀ i, Nonempty (D i)]

/-- Probability that one input matches a prescribed letter, jointly
with any event independent of that coordinate by construction. -/
theorem product_mass (i : I) (u : D i) (P : (∀ j, D j) → Prop)
    (ignores : ∀ x y, (∀ j, j ≠ i → x j = y j) → (P x ↔ P y)) :
    (∑ x, if u = x i ∧ P x then (uniform (∀ j, D j)).p x else 0) =
      (Fintype.card (D i) : ℝ)⁻¹ *
      (∑ x, if P x then (uniform (∀ j, D j)).p x else 0) := by
  let F (x : ∀ j, D j) := if u = x i ∧ P x then (uniform (∀ j, D j)).p x else 0
  have card : (Fintype.card (D i) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  apply mul_left_cancel₀ card
  rw [← mul_assoc,mul_inv_cancel₀ card,one_mul]
  calc
    _ = ∑ xy : (∀ j, D j) × D i, F xy.1 := by
      rw [Fintype.sum_prod_type]
      simp only [sum_const,card_univ,nsmul_eq_mul,← mul_sum,F]
    _ = ∑ xy : (∀ j, D j) × D i, F ((exchange i) xy).1 :=
      ((exchange i).sum_comp (fun xy => F xy.1)).symm
    _ = _ := by
      rw [Fintype.sum_prod_type]
      apply sum_congr rfl
      intro x _
      have hx (v : D i) : P (Function.update x i v) ↔ P x :=
        ignores _ _ fun _ h => Function.update_of_ne h _ _
      by_cases h : P x <;> simp [F,exchange,hx,h,uniform]

theorem coordinate_mass (i : I) (x : ∀ j, D j) :
    mass (uniform (∀ j, D j)) (fun a b => a i = b i) x = (Fintype.card (D i) : ℝ)⁻¹ := by
  simpa [mass, Law.norm] using
    product_mass i (x i) (fun _ => True) (by intros; rfl)

theorem coordinate_entropy (i : I) :
    entropy (uniform (∀ j, D j)) (fun x => x i) =
      Real.log (Fintype.card (D i)) / Real.log 2 :=
  H_uniform_mass _ (coordinate_mass i)

end PaperTools.Flow
