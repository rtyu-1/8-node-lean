import K33e.Weights.Geodesic
import K33e.Graph.Connectivity

/-! Interfaces for a marked block and for a finite expansion with relay vertices. -/
namespace K33e.Protection

open Lean.Grind
variable {V R : Type} [CommRing R] [LE R]

/-- Every physical edge is tight. Only M must support arbitrary probes. -/
def Certified (d : V → V → R) (G M : Graph V) : Prop :=
  ∃ (k : R) (r : Rows R V), Joint d (fun _ => True) M k r ∧
    ∀ x y, G x y → x ≠ y → Tight d k r x y

/-- The expansion may introduce relay vertices, but is isometric on the
original ones. Each original edge has an equal-length replacement walk.
Marks survive as single edges for later assembly. -/
def Augmented (d : V → V → R) (G M : Graph V) : Prop :=
  ∃ (W : Type) (D : W → W → R) (H N : Graph W) (f : V → W),
    Enumerated W ∧ Metric D ∧ Certified D H N ∧
    (∀ ⦃x y⦄, f x = f y → x = y) ∧
    (∀ x y, D (f x) (f y) = d x y) ∧
    (∀ x y, M x y → N (f x) (f y)) ∧
    ∀ x y, G x y → Geodesic D H (f x) (f y)

theorem Certified.augmented {d : V → V → R} {G M : Graph V} (h : Certified d G M)
    (finite : Enumerated V) (m : Metric d) (geo : Intrinsic d G) : Augmented d G M :=
  ⟨V, d, G, M, id, finite, m, h, fun _ _ e => e, fun _ _ => rfl, fun _ _ e => e,
    fun x y _ => geo x y⟩

end K33e.Protection
