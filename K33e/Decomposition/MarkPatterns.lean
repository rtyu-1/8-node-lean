import K33e.Graph.WheelOrder

/-! Allowed attachment patterns on the terminal skeletons. -/
namespace K33e
universe u
variable {V : Type u}

def K4Triangle (M : Graph V) (f : Fin 4 → V) :=
  ∃ i, ∀ x y, M (f x) (f y) → x ≠ i ∧ y ≠ i

def K4Star (M : Graph V) (f : Fin 4 → V) :=
  ∃ i, ∀ x y, M (f x) (f y) → x = i ∨ y = i

def PrismMatching (M : Graph V) (f : Fin 6 → V) :=
  ∀ x y, M (f x) (f y) → x.val % 3 = y.val % 3

def MarkedLeaf (H M : Graph V) :=
  AtMost V 3 ∨
  (AtMost V 5 ∧ ∀ x y, ¬ M x y) ∨
  (∃ h k r, WheelOrder H h k r ∧ ∀ i, i < k → ¬ M h (r i)) ∨
  (∃ f, VertexIso K4 H f ∧ (K4Triangle M f ∨ K4Star M f)) ∨
  (∃ f, VertexIso Prism H f ∧ PrismMatching M f)

end K33e
