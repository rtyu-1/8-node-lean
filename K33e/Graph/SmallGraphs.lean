import K33e.Graph.Contraction

/-! Numbered graphs used in the three-connected split analysis. -/

namespace K33e

abbrev K4 : Graph (Fin 4) := fun x y => x ≠ y
abbrev K5 : Graph (Fin 5) := fun x y => x ≠ y

/-- Vertices 3 and 4 are the only nonadjacent pair. -/
abbrev K5e : Graph (Fin 5) := fun x y => x ≠ y ∧ (x < 3 ∨ y < 3)

/-- Triangles 012 and 345 are joined by the matching 03, 14, 25. -/
abbrev Prism : Graph (Fin 6) := fun x y =>
  x ≠ y ∧ (x.val / 3 = y.val / 3 ∨ x.val % 3 = y.val % 3)

/-- The last vertex is the hub. -/
abbrev Wheel4 : Graph (Fin 5) := fun x y =>
  x ≠ y ∧ (x = 4 ∨ y = 4 ∨ (x.val + 1) % 4 = y.val ∨ (y.val + 1) % 4 = x.val)

abbrev Wheel5 : Graph (Fin 6) := fun x y =>
  x ≠ y ∧ (x = 5 ∨ y = 5 ∨ (x.val + 1) % 5 = y.val ∨ (y.val + 1) % 5 = x.val)

end K33e
