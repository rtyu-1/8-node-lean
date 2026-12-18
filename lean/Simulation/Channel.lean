import Simulation.Density
import Entropy.Conditional
import Simulation.Compare

/-!
# Feedback simulation with a global history and a downstream test

The rate is in bits. For every bounded continuation payoff one can fix
a seed so replacing the ideal channel by deterministic local functions
loses at most the specified tolerance. The sender sees only X and the
receiver sees Z and the transmitted index.
-/
noncomputable section
open scoped Classical
namespace PaperTools.Feedback
open Filter

variable {Ω U X Z Y : Type} [Fintype Ω] [Fintype X] [Fintype Z] [Fintype Y] [Nonempty Y]

def residual (μ : Law Ω) (x : Ω → X) (y : Ω → Y) :=
  entropy μ (fun a => (x a, y a)) - entropy μ x

def Replace (μ : Law Ω) (u : Ω → U) (x : U → X) (z : U → Z) (y : Ω → Y)
    (n : ℕ) (r d e : ℝ) : Prop :=
  ∃ B : ℕ, 0 < B ∧ Real.log B / Real.log 2 ≤ (n:ℝ) * (r+d) ∧
    ∀ f : (Fin n → U) → (Fin n → Y) → (Fin n → Y) → ℝ,
    (∀ v a b, 0 ≤ f v a b ∧ f v a b ≤ 1) →
    ∃ (enc : (Fin n → X) → Fin B × (Fin n → Y))
      (dec : (Fin n → Z) → Fin B → (Fin n → Y)),
    (∑ a, (iid μ n).p a * f (u ∘ a) (y ∘ a) (y ∘ a)) - e ≤
    ∑ a, (iid μ n).p a * f (u ∘ a) (enc (x ∘ u ∘ a)).2
      (dec (z ∘ u ∘ a) (enc (x ∘ u ∘ a)).1)

theorem feedback (μ : Law Ω) (u : Ω → U) (x : U → X) (z : U → Z) (y : Ω → Y)
    (r d e : ℝ) (hr : 0 ≤ r) (hd : 0 < d) (he : 0 < e)
    (markov : residual μ (x ∘ u) y = residual μ u y)
    (rate : r = residual μ (z ∘ u) y - residual μ (x ∘ u) y) :
    ∀ᶠ n : ℕ in atTop, Replace μ u x z y n r d e := by
  let p := kernel μ (x ∘ u) y
  let q := kernel μ (z ∘ u) y
  have he' : 0 < e / 3 := by linarith
  have ld : (∑ w, μ.p w * (Real.log ((p ((x ∘ u) w)).p (y w)) -
      Real.log ((q ((z ∘ u) w)).p (y w)))) = r * Real.log 2 := by
    simp only [mul_sub,Finset.sum_sub_distrib,p,q,kernel_log]
    rw [rate]
    unfold residual
    ring
  have tail := density μ (x ∘ u) (z ∘ u) y p q
    (fun _ => kernel_pos μ _ _) (fun _ => kernel_pos μ _ _) r d _ hd he' ld
  apply ((colors r d _ hr hd he').and tail).mono
  rintro n ⟨⟨B,hB,hbits,hsize⟩,bad⟩
  let C := Real.exp ((n:ℝ) * ((r+d/2)*Real.log 2))
  let P : (Fin n → X) → Law (Fin n → Y) := words p
  let Q : (Fin n → Z) → Law (Fin n → Y) := words q
  obtain ⟨c,dom⟩ := simulate P Q C _ (Real.exp_pos _).le he' hB hsize
  refine ⟨B,hB,hbits,?_⟩
  intro f hf
  have toKernel := kernel_markov μ (x ∘ u) y u
    (fun _ _ eq => congrArg x eq) markov
  have block := tensor μ u y (fun a => p (x a)) toKernel n
  obtain ⟨s,hs⟩ := compare_payoff (iid μ n) (fun a => u ∘ a)
    (fun v => x ∘ v) (fun v => z ∘ v) (fun a => y ∘ a) P c
    (fun i j b => (P i).p b ≤ C * (Q j).p b) _ he' block bad dom f hf
  refine ⟨fun i => c.enc i s,fun j => c.dec j s,?_⟩
  rw [show 3 * (e / 3) = e by ring] at hs
  exact hs

#print axioms feedback
end PaperTools.Feedback
