import Entropy.Shannon

/-!
# Independent use of a finite kernel

The conditioning variable can have arbitrary range. Equality of expectations
for all one-letter tests implies equality for every joint block test, even
when the test is not a product of one-letter functions.
-/
noncomputable section
namespace PaperTools.Feedback

def productLaw {Y : Type} [Fintype Y] (n : ℕ) (p : Fin n → Law Y) : Law (Fin n → Y) where
  p y := ∏ i, (p i).p (y i)
  nonneg y := Finset.prod_nonneg (fun i _ => (p i).nonneg (y i))
  norm := by
    rw [← Fintype.prod_sum (fun i b => (p i).p b)]
    simp only [Law.norm, Finset.prod_const_one]

private def addFirst {n : ℕ} {Y : Type} (b : Y) (u : Fin n → Y) : Fin (n+1) → Y :=
  Fin.cons (α := fun _ => Y) b u

private theorem map_first {A B : Type} {n : ℕ} (f : A → B) (a : A) (u : Fin n → A) :
    f ∘ addFirst a u = addFirst (f a) (f ∘ u) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [Function.comp_apply, addFirst, Fin.cons_zero]
  · simp only [Function.comp_apply, addFirst, Fin.cons_succ]

private theorem split_sum {A : Type} [Fintype A] {n : ℕ} (f : (Fin (n+1) → A) → ℝ) :
    ∑ t, f t = ∑ a, ∑ u : Fin n → A, f (addFirst a u) := by
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => A)) f, Fintype.sum_prod_type]
  rfl

private theorem split_expect {A : Type} [Fintype A] {n : ℕ} (w : Fin (n+1) → A → ℝ)
    (f : (Fin (n+1) → A) → ℝ) :
    ∑ t, (∏ i, w i (t i)) * f t =
      ∑ a, w 0 a * ∑ u : Fin n → A, (∏ i, w i.succ (u i)) * f (addFirst a u) := by
  rw [split_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u _
  rw [Fin.prod_univ_succ,mul_assoc]
  simp only [addFirst, Fin.cons_zero, Fin.cons_succ]

private theorem exchange {A B : Type} [Fintype A] [Fintype B]
    (p : A → ℝ) (q : B → ℝ) (f : A → B → ℝ) :
    ∑ a, p a * ∑ b, q b * f a b = ∑ b, q b * ∑ a, p a * f a b := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem tensor {Ω X Y : Type} [Fintype Ω] [Fintype Y]
    (μ : Law Ω) (x : Ω → X) (y : Ω → Y) (p : X → Law Y)
    (cond : ∀ f : X → Y → ℝ, (∑ a, μ.p a * f (x a) (y a)) =
      ∑ a, μ.p a * ∑ b, (p (x a)).p b * f (x a) b)
    (n : ℕ) (f : (Fin n → X) → (Fin n → Y) → ℝ) :
    (∑ v : Fin n → Ω, (∏ i, μ.p (v i)) * f (x ∘ v) (y ∘ v)) =
      ∑ v : Fin n → Ω, (∏ i, μ.p (v i)) *
        ∑ b, (productLaw n (p ∘ x ∘ v)).p b * f (x ∘ v) b := by
  induction n with
  | zero =>
    simp only [Fintype.sum_unique, productLaw, Fintype.prod_empty, one_mul]
    exact congrArg _ (Subsingleton.elim _ _)
  | succ n ih =>
    rw [split_expect (fun _ => μ.p), split_expect (fun _ => μ.p)]
    simp only [map_first]
    let g := fun a b => ∑ u : Fin n → Ω, (∏ i, μ.p (u i)) *
      f (addFirst a (x ∘ u)) (addFirst b (y ∘ u))
    apply Eq.trans (cond g)
    apply Finset.sum_congr rfl
    intro a _
    apply congrArg (fun z => μ.p a * z)
    unfold g
    refine Eq.trans (b := ∑ b, (p (x a)).p b * ∑ u : Fin n → Ω,
      (∏ i, μ.p (u i)) * ∑ w, (productLaw n (p ∘ x ∘ u)).p w *
      f (addFirst (x a) (x ∘ u)) (addFirst b w)) ?_ ?_
    · apply Finset.sum_congr rfl
      intro b _
      exact congrArg (fun z => (p (x a)).p b * z)
        (ih (fun u w => f (addFirst (x a) u) (addFirst b w)))
    · rw [exchange (p (x a)).p (fun u : Fin n → Ω => ∏ i, μ.p (u i))
        (fun b u => ∑ w, (productLaw n (p ∘ x ∘ u)).p w *
          f (addFirst (x a) (x ∘ u)) (addFirst b w))]
      apply Finset.sum_congr rfl
      intro u _
      apply congrArg (fun z => (∏ i, μ.p (u i)) * z)
      symm
      exact split_expect (fun i => (addFirst (p (x a)) ((p ∘ x) ∘ u) i).p)
        (f (addFirst (x a) (x ∘ u)))

#print axioms productLaw
#print axioms tensor
end PaperTools.Feedback
