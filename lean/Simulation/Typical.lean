import Entropy.Shannon

/-!
# Typicality for finite iid observations

The product law is built by enumerating the words directly. A centered
second moment calculation proves a one-sided weak law, including the
case of atoms of probability zero.
-/
noncomputable section
open scoped Classical
namespace PaperTools.Feedback

variable {Ω Ψ : Type} [Fintype Ω] [Fintype Ψ]

def iid (μ : Law Ω) (n : ℕ) : Law (Fin n → Ω) where
  p x := ∏ i, μ.p (x i)
  nonneg x := Finset.prod_nonneg (fun i _ => μ.nonneg (x i))
  norm := by
    rw [← Fintype.prod_sum (κ := fun _ : Fin n => Ω) (fun _ a => μ.p a)]
    simp [μ.norm]

theorem iid_product (μ : Law Ω) {n : ℕ} (f : Fin n → Ω → ℝ) :
    (∑ x, (iid μ n).p x * ∏ i, f i (x i)) = ∏ i, ∑ a, μ.p a * f i a := by
  rw [Fintype.prod_sum (κ := fun _ : Fin n => Ω) (fun i a => μ.p a * f i a)]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.prod_mul_distrib]
  rfl

private theorem iid_fiber (μ : Law Ω) (ν : Law Ψ) (g : Ω → Ψ)
    (push : ∀ f : Ψ → ℝ, (∑ a, μ.p a * f (g a)) = ∑ b, ν.p b * f b)
    (n : ℕ) (y : Fin n → Ψ) :
    (∑ x, if g ∘ x = y then (iid μ n).p x else 0) = (iid ν n).p y := by
  let f : Fin n → Ω → ℝ := fun i a => if g a = y i then 1 else 0
  calc
    _ = ∑ x, (iid μ n).p x * ∏ i, f i (x i) := by
      apply Finset.sum_congr rfl
      intro x _
      by_cases h : g ∘ x = y
      · have one : ∀ i, f i (x i) = 1 := fun i => if_pos (congrFun h i)
        rw [if_pos h,Finset.prod_eq_one (fun i _ => one i),mul_one]
      · have bad : ∃ i, g (x i) ≠ y i := by
          by_contra! all
          exact h (funext all)
        obtain ⟨i,ne⟩ := bad
        rw [if_neg h,Finset.prod_eq_zero (Finset.mem_univ i) (show f i (x i) = 0 from if_neg ne),
          mul_zero]
    _ = ∏ i, ∑ a, μ.p a * f i a := iid_product μ f
    _ = _ := by
      apply Finset.prod_congr rfl
      intro i _
      exact (push (fun b => if b = y i then 1 else 0)).trans (by simp)

theorem iid_map (μ : Law Ω) (ν : Law Ψ) (g : Ω → Ψ)
    (push : ∀ f : Ψ → ℝ, (∑ a, μ.p a * f (g a)) = ∑ b, ν.p b * f b)
    (n : ℕ) (test : (Fin n → Ψ) → ℝ) :
    (∑ x, (iid μ n).p x * test (g ∘ x)) = ∑ y, (iid ν n).p y * test y := by
  calc
    _ = ∑ x, ∑ y, (if g ∘ x = y then (iid μ n).p x else 0) * test y := by simp
    _ = ∑ y, (∑ x, if g ∘ x = y then (iid μ n).p x else 0) * test y := by
      rw [Finset.sum_comm]
      simp only [Finset.sum_mul]
    _ = _ := by simp only [iid_fiber μ ν g push]

theorem iid_coordinate (μ : Law Ω) (f : Ω → ℝ) {n : ℕ} (i : Fin n) :
    (∑ x, (iid μ n).p x * f (x i)) = ∑ a, μ.p a * f a := by
  let g : Fin n → Ω → ℝ := fun j a => if i = j then f a else 1
  have one (j : Fin n) :
      (∑ a, μ.p a * g j a) = if i = j then ∑ a, μ.p a * f a else 1 := by
    by_cases eq : i = j <;> simp [g,eq,μ.norm]
  have h := iid_product μ g
  simp only [one,Finset.prod_ite_eq,Finset.mem_univ,if_true] at h
  simpa [g] using h

private theorem orthogonal (μ : Law Ω) (f : Ω → ℝ) {n : ℕ} {i j : Fin n}
    (hf : (∑ a, μ.p a * f a) = 0) (neq : i ≠ j) :
    (∑ x, (iid μ n).p x * (f (x i) * f (x j))) = 0 := by
  let g : Fin n → Ω → ℝ := fun k a =>
    (if i = k then f a else 1) * (if j = k then f a else 1)
  have zero : (∑ a, μ.p a * g i a) = 0 := by simpa [g,neq.symm] using hf
  have h := (iid_product μ g).trans (Finset.prod_eq_zero (Finset.mem_univ i) zero)
  simpa only [g,Finset.prod_mul_distrib,Finset.prod_ite_eq,Finset.mem_univ,if_true] using h

theorem iid_square (μ : Law Ω) (f : Ω → ℝ) (hf : (∑ a, μ.p a * f a) = 0) (n : ℕ) :
    (∑ x, (iid μ n).p x * (∑ i, f (x i)) ^ 2) = (n : ℝ) * ∑ a, μ.p a * f a ^ 2 := by
  have diagonal (i : Fin n) :
      (∑ j : Fin n, ∑ x, (iid μ n).p x * (f (x i) * f (x j))) = ∑ a, μ.p a * f a ^ 2 := by
    rw [Finset.sum_eq_single i]
    · simp only [sq]
      exact iid_coordinate μ (fun a => f a * f a) i
    · intro j _ ne
      exact orthogonal μ f hf ne.symm
    · simp
  calc
    _ = ∑ x, ∑ i, ∑ j, (iid μ n).p x * (f (x i) * f (x j)) := by
      apply Finset.sum_congr rfl
      intro x _
      rw [sq, Finset.sum_mul_sum]
      simp only [Finset.mul_sum]
    _ = ∑ i, ∑ j, ∑ x, (iid μ n).p x * (f (x i) * f (x j)) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
    _ = _ := by simp [diagonal]

/-- One-sided concentration for the sum of a real function. The cutoff
is n times its expectation plus n times a positive tolerance. -/
theorem typical (μ : Law Ω) (f : Ω → ℝ) (d e : ℝ) (hd : 0 < d) (he : 0 < e) :
    ∀ᶠ n : ℕ in Filter.atTop,
      (∑ x : Fin n → Ω, if (n : ℝ) * ((∑ a, μ.p a * f a) + d) < ∑ i, f (x i)
        then (iid μ n).p x else 0) ≤ e := by
  let m := ∑ a, μ.p a * f a
  let z : Ω → ℝ := fun a => f a - m
  have mean : (∑ a, μ.p a * z a) = 0 := by
    simp only [z, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, μ.norm, one_mul, m, sub_self]
  let V := ∑ a, μ.p a * z a ^ 2
  have pos : 0 < e * d ^ 2 := mul_pos he (pow_pos hd _)
  obtain ⟨n₀,cut⟩ := exists_nat_gt (V / (e * d ^ 2))
  apply Filter.eventually_atTop.2
  refine ⟨n₀ + 1,?_⟩
  intro n hn
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have c : V ≤ (n : ℝ) * (e * d ^ 2) := by
    apply (div_le_iff₀ pos).mp
    exact le_trans cut.le (by exact_mod_cast (by omega : n₀ ≤ n))
  apply le_of_mul_le_mul_right _ (pow_pos (mul_pos hn' hd) 2)
  calc
    _ ≤ ∑ x, (iid μ n).p x * (∑ i, z (x i)) ^ 2 := by
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro x _
      split
      · rename_i high
        apply mul_le_mul_of_nonneg_left _ ((iid μ n).nonneg x)
        have eq : (∑ i, z (x i)) = (∑ i, f (x i)) - (n : ℝ) * m := by
          simp [z, Finset.sum_sub_distrib]
        rw [eq]
        apply pow_le_pow_left₀ (mul_pos hn' hd).le _ 2
        change (n : ℝ) * (m + d) < _ at high
        linarith only [high]
      · rw [zero_mul]
        exact mul_nonneg ((iid μ n).nonneg x) (sq_nonneg _)
    _ = (n : ℝ) * V := iid_square μ z mean n
    _ ≤ (n : ℝ) * ((n : ℝ) * (e * d ^ 2)) := mul_le_mul_of_nonneg_left c hn'.le
    _ = _ := by ring

#print axioms iid_map
#print axioms typical
end PaperTools.Feedback
