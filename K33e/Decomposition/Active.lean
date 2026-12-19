import K33e.Graph.Subdivision

/-! Five-vertex blocks have no active edges. In a triangular prism,
only matching edges may be active. For each triangle edge, one further
contraction in the subdivided graph gives the six obstruction vertices. -/

namespace K33e

open Split

set_option maxHeartbeats 1000000
local instance : DecidableRel K5e := fun _ _ => by unfold K5e; infer_instance
local instance : DecidableRel Prism := fun _ _ => by unfold Prism; infer_instance

private theorem checked {I : Type} {H : Graph I} (sym : Undirected H) (a b : I)
    (m : Point → Option I) (p q : Option I) (ok : Check (subdivide H a b) m p q) :
    Minor J (subdivide H a b) :=
  ok.realize (subdivide_sym sym a b) (c := id) (fun _ _ e => e) (fun _ _ e => e)

theorem subdivide_k5 {x y : Fin 5} (e : K5 x y) :
    Minor J (subdivide K5 x y) := by
  have sym : Undirected K5 := by unfold Undirected; decide
  have ordered (x y : Fin 5) (edge : K5 x y) (lt : x < y) :
      Minor J (subdivide K5 x y) := by
    have options : ∀ x y : Fin 5, K5 x y → x < y →
        (x = 0 ∧ y = 1) ∨
        (x = 0 ∧ y = 2) ∨
        (x = 0 ∧ y = 3) ∨
        (x = 0 ∧ y = 4) ∨
        (x = 1 ∧ y = 2) ∨
        (x = 1 ∧ y = 3) ∨
        (x = 1 ∧ y = 4) ∨
        (x = 2 ∧ y = 3) ∨
        (x = 2 ∧ y = 4) ∨
        (x = 3 ∧ y = 4) := by decide
    rcases options x y edge lt with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact checked sym 0 1
        (shores (some 0) (some 1) (some 2) (some 3) (some 4) none) none none (by decide)
    · exact checked sym 0 2
        (shores (some 0) (some 2) (some 1) (some 3) (some 4) none) none none (by decide)
    · exact checked sym 0 3
        (shores (some 0) (some 3) (some 1) (some 2) (some 4) none) none none (by decide)
    · exact checked sym 0 4
        (shores (some 0) (some 4) (some 1) (some 2) (some 3) none) none none (by decide)
    · exact checked sym 1 2
        (shores (some 1) (some 2) (some 0) (some 3) (some 4) none) none none (by decide)
    · exact checked sym 1 3
        (shores (some 1) (some 3) (some 0) (some 2) (some 4) none) none none (by decide)
    · exact checked sym 1 4
        (shores (some 1) (some 4) (some 0) (some 2) (some 3) none) none none (by decide)
    · exact checked sym 2 3
        (shores (some 0) (some 1) none (some 2) (some 3) (some 4)) none none (by decide)
    · exact checked sym 2 4
        (shores (some 0) (some 1) none (some 2) (some 4) (some 3)) none none (by decide)
    · exact checked sym 3 4
        (shores (some 0) (some 1) none (some 3) (some 4) (some 2)) none none (by decide)
  have ne : x ≠ y := e
  by_cases lt : x < y
  · exact ordered x y e lt
  · rw [subdivide_swap]
    exact ordered y x (sym e) (by omega)

theorem subdivide_k5e {x y : Fin 5} (e : K5e x y) :
    Minor J (subdivide K5e x y) := by
  have sym : Undirected K5e := by unfold Undirected; decide
  have ordered (x y : Fin 5) (edge : K5e x y) (lt : x < y) :
      Minor J (subdivide K5e x y) := by
    have options : ∀ x y : Fin 5, K5e x y → x < y →
        (x = 0 ∧ y = 1) ∨
        (x = 0 ∧ y = 2) ∨
        (x = 0 ∧ y = 3) ∨
        (x = 0 ∧ y = 4) ∨
        (x = 1 ∧ y = 2) ∨
        (x = 1 ∧ y = 3) ∨
        (x = 1 ∧ y = 4) ∨
        (x = 2 ∧ y = 3) ∨
        (x = 2 ∧ y = 4) := by decide
    rcases options x y edge lt with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩
    · exact checked sym 0 1
        (shores (some 0) (some 1) (some 2) (some 3) (some 4) none) none none (by decide)
    · exact checked sym 0 2
        (shores (some 0) (some 2) (some 1) (some 3) (some 4) none) none none (by decide)
    · exact checked sym 0 3
        (shores (some 0) (some 3) (some 4) (some 1) (some 2) none) none none (by decide)
    · exact checked sym 0 4
        (shores (some 0) (some 4) (some 3) (some 1) (some 2) none) none none (by decide)
    · exact checked sym 1 2
        (shores (some 1) (some 2) (some 0) (some 3) (some 4) none) none none (by decide)
    · exact checked sym 1 3
        (shores (some 0) (some 2) none (some 1) (some 3) (some 4)) none none (by decide)
    · exact checked sym 1 4
        (shores (some 0) (some 2) none (some 1) (some 4) (some 3)) none none (by decide)
    · exact checked sym 2 3
        (shores (some 0) (some 1) none (some 2) (some 3) (some 4)) none none (by decide)
    · exact checked sym 2 4
        (shores (some 0) (some 1) none (some 2) (some 4) (some 3)) none none (by decide)
  have ne : x ≠ y := e.1
  by_cases lt : x < y
  · exact ordered x y e lt
  · rw [subdivide_swap]
    exact ordered y x (sym e) (by omega)

theorem subdivide_prism {x y : Fin 6} (e : Prism x y) (tri : x.val / 3 = y.val / 3) :
    Minor J (subdivide Prism x y) := by
  have sym : Undirected Prism := by unfold Undirected; decide
  have ordered (x y : Fin 6) (edge : Prism x y) (tri : x.val / 3 = y.val / 3) (lt : x < y) :
      Minor J (subdivide Prism x y) := by
    have options : ∀ x y : Fin 6, Prism x y → x.val / 3 = y.val / 3 → x < y →
        (x = 0 ∧ y = 1) ∨
        (x = 0 ∧ y = 2) ∨
        (x = 1 ∧ y = 2) ∨
        (x = 3 ∧ y = 4) ∨
        (x = 3 ∧ y = 5) ∨
        (x = 4 ∧ y = 5) := by decide
    rcases options x y edge tri lt with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact checked sym 0 1
        (shores (some 0) (some 1) (some 5) (some 2) (some 4) none) (some 0) (some 3) (by decide)
    · exact checked sym 0 2
        (shores (some 0) (some 2) (some 4) (some 1) (some 5) none) (some 0) (some 3) (by decide)
    · exact checked sym 1 2
        (shores (some 0) (some 5) none (some 1) (some 2) (some 3)) (some 1) (some 4) (by decide)
    · exact checked sym 3 4
        (shores (some 0) (some 5) none (some 3) (some 4) (some 2)) (some 0) (some 1) (by decide)
    · exact checked sym 3 5
        (shores (some 0) (some 4) none (some 3) (some 5) (some 1)) (some 0) (some 2) (by decide)
    · exact checked sym 4 5
        (shores (some 4) (some 5) (some 0) (some 1) (some 3) none) (some 1) (some 2) (by decide)
  have ne : x ≠ y := e.1
  by_cases lt : x < y
  · exact ordered x y e tri lt
  · rw [subdivide_swap]
    exact ordered y x (sym e) tri.symm (by omega)

end K33e
