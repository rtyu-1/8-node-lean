import Simulation.Typical
import Entropy.Alphabet
import Entropy.Conditional

noncomputable section
open scoped Classical
namespace PaperTools.Feedback

variable {A : Type} [Fintype A]

def marg (μ : Law A) (x : A → A) : Law A where
  p := fiber μ x
  nonneg := fiber_nonneg μ x
  norm := by
    unfold fiber
    rw [Finset.sum_comm]
    simp [μ.norm]

def uniform (D : Finset A) (h : D.Nonempty) : Law A where
  p a := if a ∈ D then (D.card:ℝ)⁻¹ else 0
  nonneg a := by split <;> positivity
  norm := by
    have pos : (0:ℝ) < D.card := by exact_mod_cast Finset.card_pos.mpr h
    simp [pos.ne']

def average (p : ℕ → Law A) (f : (ℕ → A) → ℝ) : List ℕ → (ℕ → A) → ℝ
  | [], v => f v
  | i :: J, v => ∑ a, (p i).p a * average p f J (Function.update v i a)

def Balanced (p : Law A) : Prop :=
  ∃ (D : Finset A) (h : D.Nonempty), p = uniform D h

end PaperTools.Feedback
