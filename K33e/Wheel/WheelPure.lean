import K33e.Wheel.WheelExpansion

/-! Initial labels for terms of an exact wheel-metric decomposition. -/

namespace K33e.Wheel

def PureTerm {V : Type} (h : V) (z : Term V ℝ) : Prop :=
  0 < z.cost ∧ ((z.kind = .cut ∧ z.label h = 0 ∧ ∀ x, z.label x ≤ 1) ∨
    (z.kind = .k23 ∧ z.label h = 6 ∧ ∀ x, x ≠ h → z.label x ∈ [0, 2, 4, 5]))

def clockwise {V : Type} (r : Nat → V) (k : Nat) (x y : V) : Prop :=
  ∃ i, i < k ∧ x = r i ∧ y = r ((i + 1) % k)

end K33e.Wheel
