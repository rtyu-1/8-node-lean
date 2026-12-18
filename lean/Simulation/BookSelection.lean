import Simulation.Books
import Simulation.Extraction

/-!
# Simultaneous independent codebooks

On every sufficiently long block, an event of small product-measure
error admits a product of uniform codebooks with controlled average error.
A retained source has rate close to its entropy. A discarded source is
frozen to one word. All words used have positive probability.
-/

noncomputable section
open scoped Classical

namespace PaperTools.Feedback
variable {A : Type} [Fintype A]

private theorem avg_nonneg (p : ℕ → Law A) (f : (ℕ → A) → ℝ) (h : ∀ a, 0 ≤ f a)
    (I : List ℕ) (v : ℕ → A) : 0 ≤ average p f I v := by
  induction I generalizing v with
  | nil => exact h v
  | cons i I ih =>
    rw [average]
    exact Finset.sum_nonneg (fun a _ => mul_nonneg ((p i).nonneg a) (ih _))

private theorem avg_congr (p q : ℕ → Law A) (f : (ℕ → A) → ℝ)
    (I : List ℕ) (eq : ∀ i ∈ I, p i = q i) (v : ℕ → A) :
    average p f I v = average q f I v := by
  induction I generalizing v with
  | nil => rfl
  | cons i I ih =>
    rw [average, average, eq i List.mem_cons_self]
    apply Finset.sum_congr rfl
    intro a _
    rw [ih (fun j hj => eq j (List.mem_cons_of_mem _ hj))]

/-- Move a fresh source average across all the other source coordinates. -/
private theorem avg_insert (p : ℕ → Law A) (μ : Law A) (f : (ℕ → A) → ℝ)
    (i : ℕ) (I : List ℕ) (hi : i ∉ I) (v : ℕ → A) :
    average p (fun w => ∑ a, μ.p a * f (Function.update w i a)) I v =
      ∑ a, μ.p a * average p f I (Function.update v i a) := by
  induction I generalizing v with
  | nil => rfl
  | cons j J ih =>
    have ne : i ≠ j := fun h => hi (List.mem_cons.mpr (Or.inl h))
    have hJ : i ∉ J := fun h => hi (List.mem_cons.mpr (Or.inr h))
    rw [average]
    simp only [ih hJ, average, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    have ex : Function.update (Function.update v j b) i a =
        Function.update (Function.update v i a) j b := by
      funext k
      by_cases kj : k = j
      · subst k
        simp [ne.symm]
      · by_cases ki : k = i
        · subst k
          simp [ne]
        · simp [kj,ki]
    rw [ex, mul_left_comm]

private theorem unif_le {D : Finset A} (ne : D.Nonempty) (f : A → ℝ)
    {e : ℝ} (h : ∀ a ∈ D, f a ≤ e) :
    ∑ a, (uniform D ne).p a * f a ≤ e := by
  have norm : ∑ a, (uniform D ne).p a * e = e := by
    rw [← Finset.sum_mul, (uniform D ne).norm, one_mul]
  apply le_trans _ norm.le
  apply Finset.sum_le_sum
  intro a _
  by_cases ha : a ∈ D
  · exact mul_le_mul_of_nonneg_left (h a ha) ((uniform D ne).nonneg a)
  · simp [uniform, ha]

private theorem choose_one (μ : Law A) (retain : Bool) (d e : ℝ)
    (hd : 0 < d) (he : 0 < e) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ f : (Fin n → A) → ℝ, (∀ a, 0 ≤ f a) →
      (∑ a, (iid μ n).p a * f a) ≤ e / 4 →
      ∃ D : Finset (Fin n → A), D.Nonempty ∧
        (if retain then (n:ℝ)*(entropy μ id - d) ≤ Real.log D.card / Real.log 2
        else D.card = 1) ∧ ∀ a ∈ D, 0 < (iid μ n).p a ∧ f a ≤ e := by
  filter_upwards [extract_support μ d e hd he] with n hn
  intro f hf cost
  obtain ⟨D, ne, size, good⟩ := hn f hf cost
  cases retain with
  | true => exact ⟨D, ne, size, good⟩
  | false =>
    obtain ⟨x, hx⟩ := ne
    refine ⟨{x}, Finset.singleton_nonempty x, by simp, ?_⟩
    intro a ha
    rw [Finset.mem_singleton.mp ha]
    exact good x hx

/-- The source support constraint is explicit for every chosen codebook.
The threshold δ and the block-length cutoff are independent of the
payoff, even though the actual codebooks may depend on it. -/
theorem bookSelection_support (p : ℕ → Law A) (I : List ℕ) (nd : I.Nodup)
    (keep : ℕ → Bool) (d e : ℝ) (hd : 0 < d) (he : 0 < e) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in Filter.atTop,
    ∀ (v : ℕ → Fin n → A) (f : (ℕ → Fin n → A) → ℝ),
      (∀ a, 0 ≤ f a) → average (fun i => iid (p i) n) f I v ≤ δ →
      ∃ (D : ℕ → Finset (Fin n → A)) (h : ∀ i, (D i).Nonempty),
        (∀ i ∈ I, if keep i then
          (n:ℝ)*(entropy (p i) id - d) ≤ Real.log (D i).card / Real.log 2 else (D i).card = 1) ∧
        (∀ i ∈ I, ∀ a ∈ D i, 0 < (iid (p i) n).p a) ∧
        average (fun i => uniform (D i) (h i)) f I v ≤ e := by
  induction I generalizing e with
  | nil =>
    refine ⟨e, he, Filter.Eventually.of_forall ?_⟩
    intro n v f _ cost
    exact ⟨fun i => {v i}, fun i => Finset.singleton_nonempty _, by simp, by simp, cost⟩
  | cons i J ih =>
    obtain ⟨fresh, noDup⟩ := List.nodup_cons.mp nd
    obtain ⟨δ, hδ, eventual⟩ := ih noDup (e/4) (by positivity)
    refine ⟨δ, hδ, ?_⟩
    filter_upwards [eventual, choose_one (p i) (keep i) d e hd he] with n tail head
    intro v f hf cost
    let μ := iid (p i) n
    let f' := fun w => ∑ a, μ.p a * f (Function.update w i a)
    have nonneg (w) : 0 ≤ f' w :=
      Finset.sum_nonneg (fun a _ => mul_nonneg (μ.nonneg a) (hf _))
    have small : average (fun j => iid (p j) n) f' J v ≤ δ := by
      unfold f'
      rw [avg_insert _ μ f i J fresh]
      exact cost
    obtain ⟨D, ne, size, supp, bound⟩ := tail v f' nonneg small
    let q := fun j => uniform (D j) (ne j)
    let g := fun a => average q f J (Function.update v i a)
    have gb : (∑ a, μ.p a * g a) ≤ e / 4 := by
      rw [← avg_insert q μ f i J fresh v]
      exact bound
    obtain ⟨P, hp, card, good⟩ := head g (fun a => avg_nonneg q f hf J _) gb
    let E := Function.update D i P
    have ei : E i = P := Function.update_self ..
    have ej (j) (hj : j ∈ J) : E j = D j :=
      Function.update_of_ne (show j ≠ i from fun eq => fresh (eq ▸ hj)) _ _
    have en (j) : (E j).Nonempty := by
      by_cases h : j = i
      · rw [h, ei]; exact hp
      · unfold E; rw [Function.update_of_ne h]; exact ne j
    refine ⟨E, en, ?_, ?_, ?_⟩
    · intro j hj
      rcases List.mem_cons.mp hj with rfl | hj
      · rw [ei]; exact card
      · rw [ej j hj]; exact size j hj
    · intro j hj
      rcases List.mem_cons.mp hj with rfl | hj
      · rw [ei]; exact fun a ha => (good a ha).1
      · rw [ej j hj]; exact supp j hj
    · let q' := fun j => uniform (E j) (en j)
      have eq (D₁ D₂ : Finset (Fin n → A)) (h₁ : D₁.Nonempty) (h₂ : D₂.Nonempty)
          (hd' : D₁ = D₂) : uniform D₁ h₁ = uniform D₂ h₂ := by subst D₂; rfl
      have qi : q' i = uniform P hp := eq _ _ _ _ ei
      have qj (j) (hj : j ∈ J) : q' j = q j := eq _ _ _ _ (ej j hj)
      change average q' f (i :: J) v ≤ e
      rw [average, qi]
      simp only [avg_congr q' q f J qj]
      exact unif_le hp g (fun a ha => (good a ha).2)

theorem bookSelection (p : ℕ → Law A) (I : List ℕ) (nd : I.Nodup)
    (keep : ℕ → Bool) (d e : ℝ) (hd : 0 < d) (he : 0 < e) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in Filter.atTop,
    ∀ (v : ℕ → Fin n → A) (f : (ℕ → Fin n → A) → ℝ),
      (∀ a, 0 ≤ f a) → average (fun i => iid (p i) n) f I v ≤ δ →
      ∃ (D : ℕ → Finset (Fin n → A)) (h : ∀ i, (D i).Nonempty),
        (∀ i ∈ I, if keep i then
          (n:ℝ)*(entropy (p i) id - d) ≤ Real.log (D i).card / Real.log 2 else (D i).card = 1) ∧
        average (fun i => uniform (D i) (h i)) f I v ≤ e := by
  obtain ⟨δ, hδ, eventual⟩ := bookSelection_support p I nd keep d e hd he
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [eventual] with n hn
  intro v f nonneg cost
  obtain ⟨D, ne, size, _, bound⟩ := hn v f nonneg cost
  exact ⟨D, ne, size, bound⟩

#print axioms bookSelection_support
#print axioms bookSelection
end PaperTools.Feedback
end
