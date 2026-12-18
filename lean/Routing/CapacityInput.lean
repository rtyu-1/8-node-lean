import Routing.Physical

/-! The induction hypothesis counts coding sites only. -/
noncomputable section
namespace PaperTools.Net
/-- The operational assertion through k coding sites. The physical network
can have more vertices and edges. -/
def Through (k : ℕ) : Prop :=
  ∀ (V E : Type) [Fintype V] [Fintype E] (S : Finset ℕ) (φ : ℕ → V)
    (base : Diagram) (a b : E → V) (r : ℕ → ℝ) (c : E → ℝ),
    S.card ≤ k → (∀ i ∈ base.ids, 0 ≤ r i) → (∀ e, 0 ≤ c e) →
    Flow.Physical.Achievable S φ base a b r c → Flow.Routed φ base a b r c

end PaperTools.Net
