import K33e.Decomposition.Branches
import K33e.Decomposition.MarkedLeaves

/-! Witnessing the two simultaneous subdivisions of a tetrahedron. -/
namespace K33e.Tracked
variable {U V : Type} {G : Graph V} {H M : Graph U} {f : U → V}
    {D : U → U → V → Prop} (r : Tracked G H M f D)
include r

theorem opposite (sym : Undirected G) (c : Bool → Bool → U)
    (inj : ∀ ⦃s i t j⦄, c s i = c t j → s = t ∧ i = j)
    (cross : ∀ ⦃s t⦄, s ≠ t → ∀ i j, H (c s i) (c t j))
    (mark : ∀ s, M (c s true) (c s false)) : Minor J G := by
  let K := fun x y => ∃ s i j, c s i = x ∧ c s j = y
  let W := fun s => D (c s true) (c s false)
  let B : Point → V → Prop
    | .pole s i => cluster f D M K (c s i)
    | .mid s => W s
  have sep : ∀ s i t z, B (.pole s i) z → W t z → False :=
    fun _ _ t _ h k => r.excludes (K := K) (mark t)
      ⟨t,true,false,rfl,rfl⟩ ⟨t,false,true,rfl,rfl⟩ k h
  have touch : ∀ s i, ∃ z, W s z ∧ G (f (c s i)) z := by
    intro s i
    cases i with
    | false => exact (r.ear (mark s)).right
    | true => exact (r.ear (mark s)).left
  refine ⟨B,?_,?_,?_,?_⟩
  · rintro (⟨s,i⟩|⟨s⟩)
    · exact ⟨_,.inl rfl⟩
    · obtain ⟨z,h,_⟩ := touch s true
      exact ⟨z,h⟩
  · rintro (⟨s,i⟩|⟨s⟩) (⟨t,j⟩|⟨t⟩) z h k
    · obtain ⟨rfl,rfl⟩ := inj (r.unique (K := K) h k)
      rfl
    · exact False.elim (sep s i t z h k)
    · exact False.elim (sep t j s z k h)
    · rcases r.apart (mark s) (mark t) h k with p|p <;>
        exact congrArg Point.mid (inj p.1).1
  · rintro (⟨s,i⟩|⟨s⟩) x y h k
    · exact r.linked (K := K) sym _ h k
    · exact (r.ear (mark s)).connected h k
  · intro p q e
    have g := (J_iff_splitK4 p q).mp e
    clear e
    cases p <;> cases q <;> simp only [splitK4] at g
    · rename_i s i t j
      apply r.adjacent (K := K) sym (cross g i j)
      rintro ⟨a,b,d,e,l⟩
      exact g ((inj e).1.symm.trans (inj l).1)
    · rename_i s i t
      subst t
      obtain ⟨z,h,k⟩ := touch s i
      exact ⟨_,z,.inl rfl,h,k⟩
    · rename_i s t j
      subst t
      obtain ⟨z,h,k⟩ := touch s j
      exact ⟨z,_,h,.inl rfl,sym k⟩

theorem pair (sym : Undirected G) (free : JFree G) (g : Fin 4 → U)
    (iso : VertexIso K4 H g) (x y z w : Fin 4)
    (e : M (g x) (g y)) (h : M (g z) (g w)) :
    x = z ∨ x = w ∨ y = z ∨ y = w := by
  apply Classical.byContradiction
  intro fail
  have n : x ≠ y := (iso.edge _ _).mpr (r.sub e)
  have t : z ≠ w := (iso.edge _ _).mpr (r.sub h)
  let u := fun s i : Bool => if s then (if i then x else y) else (if i then z else w)
  have unique : ∀ ⦃s i t j⦄, u s i = u t j → s = t ∧ i = j := by
    intro s i a j
    unfold u
    grind
  apply free
  apply r.opposite sym (fun s i => g (u s i))
  · exact fun _ _ _ _ p => unique (iso.injective p)
  · intro s a sa i j
    exact (iso.edge _ _).mp (fun eq => sa (unique eq).1)
  · intro s
    cases s
    · exact h
    · exact e

theorem leaf (sym : Undirected G) (free : JFree G)
    (finite : Enumerated U) (hs : Undirected H) (simple : Loopless H)
    (tri : ThreeConnected H) (safe : JFree H) : MarkedLeaf H M :=
  classifyMarked finite hs simple tri safe r.symm r.sub
    (fun _ _ e => free.ofMinor (r.subdivided sym e)) (r.pair sym free)

end K33e.Tracked
