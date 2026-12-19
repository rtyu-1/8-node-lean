import K33e.Weights.Protection
import K33e.Graph.Separation

namespace K33e
variable {V R : Type} [Lean.Grind.CommRing R]

/-- A shortest walk for the edge lengths supplied by d. -/
inductive Geodesic (d : V → V → R) (G : Graph V) : V → V → Prop where
  | stay (x) : Geodesic d G x x
  | step {x z y} : G x z → Geodesic d G z y → d x y = d x z + d z y → Geodesic d G x y

def Intrinsic (d : V → V → R) (G : Graph V) := ∀ x y, Geodesic d G x y

end K33e
