import Contraction.Contraction

/-!
# Finite protocols with independent random tapes

A finite seed can contain all private and shared random tapes. Its law
is independent of the messages. For an execution with a fixed seed we
apply the deterministic contraction theorem. Conditioning on the seed
can only decrease the entropy of the joint transcript on a physical link.
The conditional-entropy decomposition below is proved by computing the
probability of each fiber on the finite product space.
-/

noncomputable section
open scoped Classical

namespace PaperTools
open NCC41.ZeroRecovery NCC41.Paper NCC41.Paper.Bound NCC41.Paper.Constructive
open Pairing

variable {Θ Ω : Type} [Fintype Θ] [Fintype Ω] (ν : Law Θ) (μ : Law Ω)

def Law.prod : Law (Θ × Ω) where
  p z := ν.p z.1 * μ.p z.2
  nonneg z := mul_nonneg (ν.nonneg z.1) (μ.nonneg z.2)
  norm := by
    rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum, μ.norm, mul_one, ν.norm]

/-- Observations are evaluated with the chosen random tapes. -/
def mixed (v : Θ → ℕ → Ω → ℕ) (i : ℕ) (z : Θ × Ω) : ℕ :=
  v z.1 i z.2

omit [Fintype Θ] [Fintype Ω] in
theorem agree_slice (v : Θ → ℕ → Ω → ℕ) (m : Mask) (θ : Θ) (a b : Ω) :
    agree (mixed v) m (θ,a) (θ,b) ↔ agree (v θ) m a b := by
  induction m generalizing v with
  | nil => rfl
  | cons h t ih =>
    rw [agree, agree]
    exact and_congr Iff.rfl (ih (fun u i x => v u (i+1) x))

private theorem slice_mass (R : Θ × Ω → Θ × Ω → Prop) (θ : Θ) (x : Ω) :
    mass (ν.prod μ) (fun a b => R a b ∧ same Prod.fst a b) (θ,x) =
      ν.p θ * mass μ (fun a b => R (θ,a) (θ,b)) x := by
  unfold mass
  rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  calc
    _ = ∑ φ : Θ, if θ = φ then
        (if R (θ,x) (θ,y) then ν.p θ * μ.p y else 0) else 0 := by
      apply Finset.sum_congr rfl
      intro φ _
      by_cases h : θ = φ
      · subst φ
        simp [same, Law.prod]
      simp [same, h]
    _ = _ := by simp [mul_ite]

private theorem seed_mass (θ : Θ) (x : Ω) :
    mass (ν.prod μ) (same Prod.fst) (θ,x) = ν.p θ := by
  have h := slice_mass ν μ (fun _ _ => True) θ x
  simp only [true_and] at h
  simpa only [mass, if_true, μ.norm, mul_one] using h

/-- The entropy conditioned on the seed is the weighted mean of the
entropies computed on the separate executions. -/
theorem H_given_seed (R : Θ × Ω → Θ × Ω → Prop) (hr : Equivalence R) :
    H (ν.prod μ) (fun a b => R a b ∧ same Prod.fst a b) -
        H (ν.prod μ) (same Prod.fst) =
      ∑ θ, ν.p θ * H μ (fun a b => R (θ,a) (θ,b)) := by
  unfold H
  rw [← sub_div, ← Finset.sum_sub_distrib, Fintype.sum_prod_type, div_eq_mul_inv,
    Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro θ _
  rw [div_eq_mul_inv, ← mul_assoc, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  rw [slice_mass, seed_mass]
  change ν.p θ * μ.p x * _ - ν.p θ * μ.p x * _ = _
  rcases (ν.nonneg θ).eq_or_lt with hθ | hθ
  · simp [← hθ]
  rcases (μ.nonneg x).eq_or_lt with hx | hx
  · simp [← hx]
  have hs : Equivalence (fun a b => R (θ,a) (θ,b)) :=
    ⟨fun _ => hr.refl _, fun h => hr.symm h, fun h h' => hr.trans h h'⟩
  rw [Real.log_mul hθ.ne' (mass_pos μ hs hx).ne']
  ring

theorem H_mixture (R : Θ × Ω → Θ × Ω → Prop) (hr : Equivalence R) :
    (∑ θ, ν.p θ * H μ (fun a b => R (θ,a) (θ,b))) ≤ H (ν.prod μ) R := by
  rw [← H_given_seed ν μ R hr]
  have hall : Equivalence (fun _ _ : Θ × Ω => True) :=
    ⟨fun _ => trivial, fun _ => trivial, fun _ _ => trivial⟩
  have h := H_strong (ν.prod μ) hr (same_equivalence Prod.fst) hall
    (fun _ _ _ => trivial) (fun _ _ _ => trivial)
  rwa [H_zero, sub_zero] at h

theorem ent_mixture (v : Θ → ℕ → Ω → ℕ) (m : Mask) :
    (∑ θ, ν.p θ * ent μ (v θ) m) ≤ ent (ν.prod μ) (mixed v) m := by
  apply le_trans _ (H_mixture ν μ _ (agree_equiv (mixed v) m))
  apply le_of_eq
  apply Finset.sum_congr rfl
  intro θ _
  rw [H_congr μ (agree_slice v m θ)]
  rfl

/-- A random variable depending only on the message sample has the
same entropy after adjoining the independent seed. -/
theorem H_prod_snd (R : Ω → Ω → Prop) :
    H (ν.prod μ) (fun a b => R a.2 b.2) = H μ R := by
  have hm (θ : Θ) (x : Ω) :
      mass (ν.prod μ) (fun a b => R a.2 b.2) (θ,x) = mass μ R x := by
    unfold mass
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro y _
    by_cases h : R x y
    · simp only [if_pos h, Law.prod, ← Finset.sum_mul, ν.norm, one_mul]
    simp only [if_neg h, Finset.sum_const_zero]
  unfold H
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  simp only [hm]
  simp only [Law.prod, ← Finset.sum_mul, ν.norm, one_mul]

theorem ent_fixed (v : Θ → ℕ → Ω → ℕ) (m : Mask)
    (fixed : ∀ θ φ x, agree (mixed v) m (θ,x) (φ,x)) (θ : Θ) :
    ent (ν.prod μ) (mixed v) m = ent μ (v θ) m := by
  unfold ent
  rw [← H_prod_snd ν μ (agree (v θ) m)]
  apply H_congr
  rintro ⟨s,x⟩ ⟨t,y⟩
  have e := agree_equiv (mixed v) m
  change _ ↔ agree (v θ) m x y
  rw [← agree_slice v m θ]
  exact ⟨fun h => e.trans (fixed θ s x) (e.trans h (fixed t θ y)),
    fun h => e.trans (fixed s θ x) (e.trans h (fixed θ t y))⟩

private theorem mean_edges (v : Θ → ℕ → Ω → ℕ) (g : Diagram)
    (edges : List (Link ℝ)) (prices : ∀ e ∈ edges, 0 ≤ e.price) :
    (∑ θ, ν.p θ *
      (edges.map fun e => e.price * ent μ (v θ) (g.tape e.dirs g.events)).sum) ≤
      (edges.map fun e => e.price * ent (ν.prod μ) (mixed v) (g.tape e.dirs g.events)).sum := by
  induction edges with
  | nil => simp
  | cons e es ih =>
    simp only [List.map_cons, List.sum_cons, mul_add, Finset.sum_add_distrib]
    apply add_le_add _ (ih (fun a ha => prices a (List.mem_cons_of_mem _ ha)))
    have h := mul_le_mul_of_nonneg_left (ent_mixture ν μ v (g.tape e.dirs g.events))
      (prices e List.mem_cons_self)
    rw [Finset.mul_sum] at h
    apply le_trans _ h
    apply le_of_eq
    apply Finset.sum_congr rfl
    intro θ _
    ring

/-- Independent random tapes do not weaken the bound. The message
observations must not depend on the seed. On the right hand side the seed
is neither made public nor included in the edge observations. -/
theorem contraction_randomized {g : Diagram} {edges : List (Link ℝ)} {ops : List Op}
    (plan : Construction g edges ops) (v : Θ → ℕ → Ω → ℕ)
    (prices : ∀ e ∈ edges, 0 ≤ e.price)
    (run : ∀ θ, Executes g μ (v θ))
    (fixed : ∀ i ∈ g.ids, ∀ θ φ x, agree (mixed v) (g.value i) (θ,x) (φ,x)) :
    bill g.ids (beta ops) (fun i => ent (ν.prod μ) (mixed v) (g.value i)) ≤
      (edges.map fun e => e.price * ent (ν.prod μ) (mixed v) (g.tape e.dirs g.events)).sum := by
  let c := bill g.ids (beta ops) (fun i => ent (ν.prod μ) (mixed v) (g.value i))
  have cost_eq (θ : Θ) : c = bill g.ids (beta ops) (fun i => ent μ (v θ) (g.value i)) := by
    unfold c bill
    congr 1
    apply List.map_congr_left
    intro i hi
    dsimp only
    rw [ent_fixed ν μ v _ (fixed i hi) θ]
  have hc : c = ∑ θ, ν.p θ * c := by rw [← Finset.sum_mul, ν.norm, one_mul]
  apply le_trans _ (mean_edges ν μ v g edges prices)
  apply le_trans hc.le
  apply Finset.sum_le_sum
  intro θ _
  apply mul_le_mul_of_nonneg_left _ (ν.nonneg θ)
  rw [cost_eq θ]
  exact contraction plan (run θ)

#print axioms H_given_seed
#print axioms ent_mixture
#print axioms contraction_randomized

end PaperTools
end
