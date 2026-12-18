import Contraction.Theorems

/-! Metric prices and the induction hypothesis for the two quotient networks. -/
noncomputable section
namespace PaperTools.Merger
open Diagram NCC41.Paper.Bound Feedback

structure Semi (S : Finset ℕ) (d : ℕ → ℕ → ℝ) : Prop where
  nonneg : ∀ x ∈ S, ∀ y ∈ S, 0 ≤ d x y
  diag : ∀ x ∈ S, d x x = 0
  symm : ∀ x ∈ S, ∀ y ∈ S, d x y = d y x
  triangle : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, d x y ≤ d x z + d z y

structure Located (g : Diagram) (S : Finset ℕ) : Prop where
  ids : ∀ i ∈ g.ids, g.src i ∈ S ∧ g.dst i ∈ S
  arcs : ∀ e ∈ g.arcs, g.sender e ∈ S ∧ g.receiver e ∈ S

def Small (n : ℕ) : Prop :=
  ∀ (g : Diagram) (a : Child ℝ) (S : Finset ℕ) (d : ℕ → ℕ → ℝ),
    S.card ≤ n → Semi S d → Geometry g a →
    (∀ i ∈ g.ids, source g a i ∈ S ∧ sink g a i ∈ S ∧
      a.coeff i = d (source g a i) (sink g a i)) →
    (∀ e ∈ a.dirs, orig g a e ∈ S ∧ dest g a e ∈ S ∧
      a.price e = d (orig g a e) (dest g a e)) →
    ExecutableLower g a

end PaperTools.Merger
