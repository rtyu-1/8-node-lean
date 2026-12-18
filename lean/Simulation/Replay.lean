import Simulation.Stages
import Contraction.Operational

noncomputable section
open scoped Classical
namespace PaperTools.Feedback
open Diagram NCC41.ZeroRecovery NCC41.Paper NCC41.Paper.Bound NCC41.Paper.Constructive

variable {Ω : Type} {n : ℕ}

def matchesInputs (g : Diagram) (v : ℕ → Ω → ℕ) (L : Bits)
    (S : (Fin n → Ω) → Prop) (w : ℕ → Fin n → Ω) : Prop :=
  ∃ b, S b ∧ ∀ i ∈ g.ids, L i = true → w i = obs v (g.value i) ∘ b

def active (K L : Bits) : Bits := fun i => !K i && L i

def replay (g : Diagram) (v : ℕ → Ω → ℕ) (a : Child ℝ) (K L : Bits)
    (S : (Fin n → Ω) → Prop) (rates : ℕ → ℝ) (d : ℝ) : Prop :=
  ∀ t < g.length, Packet
    (localObs g v a K L t (a.block (node (g.sender (g.dir t)))))
    (localObs g v a K L t (a.block (node (g.receiver (g.dir t)))))
    (sym g v a t) S ((n:ℝ) * (rates t + d))

end PaperTools.Feedback
