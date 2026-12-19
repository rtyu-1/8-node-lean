import K33e.Graph.Subdivision
import K33e.Graph.WheelOrder

/-!
# An external path on a spoke forces the obstruction

The two corners on one side are the hub and the spoke's rim end. The
other two are the neighbouring vertices around the rim. The new vertex
and the interior of the long rim arc give the two opposite ears.
-/

namespace K33e

universe u
variable {V : Type u} {G : Graph V} {h : V} {r : Nat → V} {k : Nat}

private theorem atZero (w : WheelOrder G h k r) (sym : Undirected G) :
    Minor J (subdivide G h (r 0)) := by
  let A := subdivide G h (r 0)
  have und : Undirected A := subdivide_sym sym _ _
  have size := w.size
  have rim (i j : Nat) (hi : i < k) (hj : j < k) (e : RimEdge k i j) :
      A (some (r i)) (some (r j)) :=
    ⟨(w.rim hi hj).mpr e, fun no =>
      no.elim (fun p => w.outside hi p.1) (fun p => w.outside hj p.2)⟩
  have spoke (i : Nat) (hi : i < k) (ne : i ≠ 0) : A (some h) (some (r i)) :=
    ⟨w.spoke hi, fun no => no.elim (fun p => ne (w.injective hi (by omega) p.2))
      (fun p => w.outside hi p.2)⟩
  let corner (s i : Bool) : Option V :=
    if s then (if i then some h else some (r 0))
    else (if i then some (r 1) else some (r (k-1)))
  let arc (z : Option V) := ∃ i, 2 ≤ i ∧ i < k-1 ∧ z = some (r i)
  let D (s : Bool) (z : Option V) := if s then z = none else arc z
  have interval (i j : Nat) (lo : 2 ≤ i) (hi : j < k-1) (le : i ≤ j) :
      Walk A arc (some (r i)) (some (r j)) := by
    apply walkInterval (fun x => some (r x)) le
    · intro x _ _
      exact ⟨x, by omega, by omega, rfl⟩
    · intro x _ _
      exact rim _ _ (by omega) (by omega) (.inl rfl)
  apply oppositeEars_J und corner D
  · intro s i t j e
    have h0 := w.outside (by omega : 0 < k)
    have h1 := w.outside (by omega : 1 < k)
    have h2 := w.outside (by omega : k-1 < k)
    have h01 : r 0 ≠ r 1 := fun eq => (by have := w.injective (by omega) (by omega) eq; omega)
    have h02 : r 0 ≠ r (k-1) := fun eq => (by have := w.injective (by omega) (by omega) eq; omega)
    have h12 : r 1 ≠ r (k-1) := fun eq => (by have := w.injective (by omega) (by omega) eq; omega)
    cases s <;> cases i <;> cases t <;> cases j <;> simp [corner] at e ⊢ <;> grind
  · intro s t i
    cases s with
    | true => cases t <;> cases i <;> simp [D, corner]
    | false =>
      rintro ⟨j, lo, hi, eq⟩
      have lt : j < k := by omega
      cases t <;> cases i <;> simp [corner] at eq
      · have := w.injective (by omega) lt eq
        omega
      · have := w.injective (by omega) lt eq
        omega
      · have := w.injective (by omega) lt eq
        omega
      · exact w.outside lt eq.symm
  · intro s t x hs ht
    cases s <;> cases t
    · rfl
    · obtain ⟨_, _, _, eq⟩ := hs
      cases (show x = none from ht).symm.trans eq
    · obtain ⟨_, _, _, eq⟩ := ht
      cases (show x = none from hs).symm.trans eq
    · rfl
  · intro i j
    cases i <;> cases j
    · exact rim 0 (k-1) (by omega) (by omega) (by unfold RimEdge; omega)
    · exact rim 0 1 (by omega) (by omega) (.inl rfl)
    · exact spoke (k-1) (by omega) (by omega)
    · exact spoke 1 (by omega) (by omega)
  · intro s
    cases s with
    | true =>
      refine ⟨?_, ⟨none, rfl, .inl rfl⟩, ⟨none, rfl, .inr rfl⟩⟩
      rintro x y hx hy
      have eq : x = y := (show x = none from hx).trans (show y = none from hy).symm
      rw [← eq]
      exact .stay hx
    | false =>
      refine ⟨?_, ⟨some (r 2), ⟨2, by omega, by omega, rfl⟩,
        rim 1 2 (by omega) (by omega) (.inl rfl)⟩,
        ⟨some (r (k-2)), ⟨k-2, by omega, by omega, rfl⟩,
          rim (k-1) (k-2) (by omega) (by omega) (by unfold RimEdge; omega)⟩⟩
      rintro x y ⟨i, lo, hi, rfl⟩ ⟨j, lo', hi', rfl⟩
      by_cases le : i ≤ j
      · exact interval i j lo hi' le
      · exact (interval j i lo' hi (by omega)).reverse und

theorem WheelOrder.subdivide_spoke (w : WheelOrder G h k r) (sym : Undirected G)
    {i : Nat} (hi : i < k) : Minor J (subdivide G h (r i)) := by
  obtain ⟨t, order, eq⟩ := w.rotate i hi
  rw [← eq]
  exact atZero order sym

end K33e
