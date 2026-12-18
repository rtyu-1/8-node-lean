import Simulation.Channel

/-! Finite block protocols described on their successful inputs. -/
noncomputable section
open scoped Classical
namespace PaperTools.Feedback
open Filter

variable {Ω : Type} [Fintype Ω] {n : ℕ}

def cover (μ : Law Ω) (n : ℕ) (u : Ω → Ω) (S : (Fin n → Ω) → Prop) : ℝ :=
  ∑ w, if ∃ a, S a ∧ u ∘ w = u ∘ a then (iid μ n).p w else 0

/-- A color transmission is a real local encoding step on the successful
histories. The sender also keeps a copy of its simulated output. -/
def Packet (x z y : Ω → Ω) (S : (Fin n → Ω) → Prop) (budget : ℝ) : Prop :=
  ∃ B : ℕ, 0 < B ∧ Real.log B / Real.log 2 ≤ budget ∧
    ∃ (enc : (Fin n → Ω) → Fin B × (Fin n → Ω))
      (dec : (Fin n → Ω) → Fin B → (Fin n → Ω)),
    ∀ a, S a → (enc (x ∘ a)).2 = y ∘ a ∧ dec (z ∘ a) (enc (x ∘ a)).1 = y ∘ a

structure Stage (μ : Law Ω) (u x z y next : Ω → Ω) (r : ℝ) : Prop where
  sender : ∀ i j, u i = u j → x i = x j
  receiver : ∀ i j, u i = u j → z i = z j
  progression : ∀ i j, next i = next j ↔ u i = u j ∧ y i = y j
  markov : residual μ x y = residual μ u y
  rate : r = residual μ z y - residual μ x y
  nonneg : 0 ≤ r

end PaperTools.Feedback
