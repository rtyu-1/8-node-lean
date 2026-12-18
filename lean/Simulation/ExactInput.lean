import Simulation.Encoder
import Contraction.CutPacking

/-! Finite zero-error child codes, and paths used to test their prices. -/
noncomputable section
namespace PaperTools.Feedback
open Diagram NCC41.Paper.Bound

/-- A child bound applicable to every finite, zero-error code, with the
actual alphabet size charged at each scheduled crossing transmission. -/
def ExactLower (base : Diagram) (a : Child ℝ) : Prop :=
  ∀ g, Pairing.SameGraph base g →
  ∀ (A : Type) (_ : Fintype A) (D : ℕ → Finset A), (∀ i, (D i).Nonempty) →
  ∀ (wires : ℕ → ℕ) (M : Machine A g a wires),
  (∀ w, valid g D w → M.correct w) →
    bill g.ids a.coeff (fun i => Real.log (D i).card / Real.log 2) ≤
      ((g.events.map fun t => if g.dir t ∈ a.dirs then
        a.price (g.dir t) * (Real.log (wires t) / Real.log 2) else 0)).sum

def orig (g : Diagram) (a : Child ℝ) (d : ℕ) := a.block (node (g.sender d))
def dest (g : Diagram) (a : Child ℝ) (d : ℕ) := a.block (node (g.receiver d))
def source (g : Diagram) (a : Child ℝ) (i : ℕ) := a.block (node (g.src i))
def sink (g : Diagram) (a : Child ℝ) (i : ℕ) := a.block (node (g.dst i))

inductive Route (g : Diagram) (a : Child ℝ) (s : ℕ) : ℕ → ℝ → Prop
  | nil : Route g a s s 0
  | step {x : ℕ} {r : ℝ} (d : ℕ) (hd : d ∈ a.dirs) (start : orig g a d = x)
      (earlier : Route g a s x r) : Route g a s (dest g a d) (r + a.price d)

def Reversible (g : Diagram) (a : Child ℝ) : Prop :=
  ∀ d ∈ a.dirs, ∃ e ∈ a.dirs, orig g a e = dest g a d ∧ dest g a e = orig g a d ∧
    a.price e = a.price d

def Star (g : Diagram) (a : Child ℝ) : Prop :=
  ∃ b, ∀ i ∈ g.ids, source g a i = b ∨ sink g a i = b

end PaperTools.Feedback
