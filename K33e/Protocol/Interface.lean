import Std

/-! Local inequalities used to price one change of a region potential.
The two occurrences of a coatom refer to the same state entry even when
the coatom is also one of the positively weighted regions. -/

namespace K33e.Protocol

open Lean.Grind

abbrev Region (V : Type) := V → Prop
abbrev State (V R : Type) := Region V → R

def except {V : Type} (z : V) : Region V := fun x => x ≠ z

noncomputable def bit (R : Type) [CommRing R] (p : Prop) : R := by
  classical
  exact if p then 1 else 0

variable {V A R : Type} [CommRing R] [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R]

/-- Lower bound on the change of the potential when disclosing an input. -/
structure DisclosureBound (d : V → V → R)
    (potential : State V R → R) : Prop where
  nonneg : ∀ u v, 0 ≤ d u v
  strip : ∀ (s t : V) (J : Region V → R) (i : V → R) (f g : State V R),
    (∀ C, 0 ≤ J C) → (∀ z, 0 ≤ i z) →
    (∀ C : Region V, ∀ z, ¬ C z → i z ≤ J C) →
    (∀ C, f C - g C = bit R (C s) * J C) →
    (∀ z, f (except z) - g (except z) = bit R (z ≠ s) * i z) →
    d s t * i t ≤ potential f - potential g

def insert (x : A) (S : A → Prop) := fun a => a = x ∨ S a

def inc (H : (A → Prop) → R) (x : A) (S : A → Prop) := H (insert x S) - H S

/-- H is the joint entropy of a set of labels, possibly conditional on public coins.
Only monotonicity and diminishing single-label increments are needed. -/
structure Shannon (H : (A → Prop) → R) : Prop where
  mono : ∀ S T : A → Prop, (∀ a, S a → T a) → H S ≤ H T
  dimin : ∀ x (S T : A → Prop), (∀ a, S a → T a) → inc H x T ≤ inc H x S

end K33e.Protocol
