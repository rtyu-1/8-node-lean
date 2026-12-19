import K33e.Decomposition.Tracking
import K33e.Decomposition.Active
import K33e.Decomposition.ActiveWheel
import K33e.Graph.Classification
import K33e.Decomposition.MarkPatterns

/-! From the unmarked classification and the subdivision obstructions
to the possible marked leaves of a decomposition. -/
namespace K33e

universe u
variable {V : Type u} {H M : Graph V}

/-- A pairwise-intersecting edge family is either a star or supported
on three vertices. In K₄ this leaves a triangle avoiding all its edges
in the star case, or a vertex incident with no marked edge. -/
theorem markedK4 {f : Fin 4 → V} (und : Undirected M)
    (pair : ∀ x y z w, M (f x) (f y) → M (f z) (f w) →
      x = z ∨ x = w ∨ y = z ∨ y = w) :
    K4Triangle M f ∨ K4Star M f := by
  apply Classical.or_iff_not_imp_right.mpr
  intro noStar
  have avoid : ∀ i, ∃ x y, M (f x) (f y) ∧ x ≠ i ∧ y ≠ i := by
    intro i
    apply Classical.byContradiction
    intro no
    apply noStar
    refine ⟨i, ?_⟩
    intro x y e
    by_cases h : x = i
    · exact .inl h
    · exact .inr (Classical.byContradiction (fun q => no ⟨x, y, e, h, q⟩))
  have next : ∀ x y, M (f x) (f y) → ∃ z, M (f y) (f z) ∧ z ≠ x := by
    intro x y e
    obtain ⟨a,b,d,na,nb⟩ := avoid x
    rcases pair x y a b e d with p | p | p | p
    · exact False.elim (na p.symm)
    · exact False.elim (nb p.symm)
    · exact ⟨b, p.symm ▸ d, nb⟩
    · exact ⟨a, p.symm ▸ und d, na⟩
  obtain ⟨x, y, xy, _, _⟩ := avoid 0
  obtain ⟨z, yz, zx⟩ := next x y xy
  obtain ⟨w, xw, wy⟩ := next y x (und xy)
  have unused : ∀ a b c : Fin 4, ∃ i, i ≠ a ∧ i ≠ b ∧ i ≠ c := by decide
  obtain ⟨i, ix, iy, iz⟩ := unused x y z
  have zw := pair y z x w yz xw
  have nx : x ≠ y := by
    intro h; subst y
    obtain ⟨a,b,d,p,q⟩ := avoid x
    have := pair x x a b xy d
    grind only
  have eq : w = z := by grind only
  subst w
  refine ⟨i, ?_⟩
  intro a b e
  have p := pair a b x y e xy
  have q := pair a b y z e yz
  have r := pair a b x z e xw
  grind only

private theorem unmarkedFive {F : Graph (Fin 5)} {f : Fin 5 → V}
    (iso : VertexIso F H f) (sub : ∀ ⦃x y⦄, M x y → H x y)
    (safe : ∀ x y, M x y → JFree (subdivide H x y))
    (bad : ∀ ⦃i j⦄, F i j → Minor J (subdivide F i j)) :
    AtMost V 5 ∧ ∀ x y, ¬ M x y := by
  constructor
  · refine ⟨(List.finRange 5).map f, by simp, ?_⟩
    intro x
    obtain ⟨i, rfl⟩ := iso.surjective x
    exact List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩
  · intro x y e
    obtain ⟨i, rfl⟩ := iso.surjective x
    obtain ⟨j, rfl⟩ := iso.surjective y
    exact safe _ _ e ((bad ((iso.edge i j).mpr (sub e))).trans (iso.subdivide_minor i j))

/-- The two tests used on marked edges are single-edge subdivision and,
for K₄, intersection of any two marked edges. -/
theorem classifyMarked (finite : Enumerated V)
    (sym : Undirected H) (simple : Loopless H) (tri : ThreeConnected H)
    (free : JFree H) (und : Undirected M) (sub : ∀ ⦃x y⦄, M x y → H x y)
    (safe : ∀ x y, M x y → JFree (subdivide H x y))
    (pair : ∀ f, VertexIso K4 H f → ∀ x y z w : Fin 4,
      M (f x) (f y) → M (f z) (f w) → x = z ∨ x = w ∨ y = z ∨ y = w) :
    MarkedLeaf H M := by
  rcases classifyThreeConnected finite sym simple tri free with
    tiny | ⟨f, iso⟩ | ⟨f, iso⟩ | ⟨f, iso⟩ | ⟨f, iso⟩ | ⟨h, k, r, w⟩
  · exact .inl tiny
  · exact .inr (.inr (.inr (.inl ⟨f, iso, markedK4 und (pair f iso)⟩)))
  · exact .inr (.inl (unmarkedFive iso sub safe (fun _ _ e => subdivide_k5 e)))
  · exact .inr (.inl (unmarkedFive iso sub safe (fun _ _ e => subdivide_k5e e)))
  · refine .inr (.inr (.inr (.inr ⟨f, iso, ?_⟩)))
    intro i j m
    have e := (iso.edge i j).mpr (sub m)
    exact e.2.resolve_left (fun p => safe _ _ m
      ((subdivide_prism e p).trans (iso.subdivide_minor i j)))
  · exact .inr (.inr (.inl ⟨h, k, r, w, fun _ lt m => safe _ _ m (w.subdivide_spoke sym lt)⟩))

end K33e
