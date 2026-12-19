import K33e.Graph.Connectivity

/-! A reduction for finite 3-connected graphs. We allow a neighbour of a
contracted vertex to have been adjacent to both endpoints of the edge. -/
namespace K33e

universe u v

/-- Splitting i into f i and b gives exactly G. The two sets of old
neighbours need not be disjoint. -/
structure Split {I : Type u} {V : Type v} (H : Graph I) (G : Graph V)
    (i : I) (f : I → V) (b : V) : Prop where
  injective : ∀ ⦃x y⦄, f x = f y → x = y
  outside : ∀ x, f x ≠ b
  cover : ∀ x, x = b ∨ ∃ y, f y = x
  edge : G (f i) b
  away : ∀ ⦃x y⦄, x ≠ i → y ≠ i → (H x y ↔ G (f x) (f y))
  star : ∀ ⦃x⦄, x ≠ i → (H i x ↔ G (f i) (f x) ∨ G b (f x))
  left : ∃ x y, x ≠ i ∧ y ≠ i ∧ x ≠ y ∧ G (f i) (f x) ∧ G (f i) (f y)
  right : ∃ x y, x ≠ i ∧ y ≠ i ∧ x ≠ y ∧ G b (f x) ∧ G b (f y)

variable {V : Type u} {G : Graph V} {P C : V → Prop} {a b z : V}

theorem Part.flip (h : Part G P C) (sym : Undirected G) :
    Part G P (fun x => P x ∧ ¬ C x) := by
  obtain ⟨x, cx⟩ := h.inside
  exact ⟨fun _ p => p.1, h.outside, ⟨x, h.subset cx, fun k => k.2 cx⟩,
    fun _ _ p q e => ⟨q, fun d => p.2 (h.closed d p.1 (sym e))⟩⟩

theorem Part.avoidEdge (h : Part G P C) (sym : Undirected G) (e : G a b) :
    ∃ D, Part G P D ∧ ¬ D a ∧ ¬ D b := by
  by_cases ca : C a
  · exact ⟨_, h.flip sym, fun p => p.2 ca, fun p => p.2 (h.closed ca p.1 e)⟩
  by_cases cb : C b
  · exact ⟨_, h.flip sym, fun p => p.2 (h.closed cb p.1 (sym e)), fun p => p.2 cb⟩
  exact ⟨_, h, ca, cb⟩

def Away (a b z : V) := fun x => x ≠ a ∧ x ≠ b ∧ x ≠ z

def Contractible {V : Type u} (G : Graph V) (a b : V) :=
  G a b ∧ ∀ z, Linked G (Away a b z)

/-- In a three-connected graph every component left by deleting a,b,z
has an edge to z. The same argument works for a union of components. -/
theorem Part.neighbour (h : Part G (Away a b z) C) (tri : ThreeConnected G)
    (sym : Undirected G) : ∃ c, C c ∧ G z c := by
  apply Classical.byContradiction
  intro no
  obtain ⟨t, ⟨ta, tb, _⟩, nt⟩ := h.outside
  apply Part.notLinked (C := C) _ (tri.2 a b)
  refine ⟨fun _ p => ⟨(h.subset p).1, (h.subset p).2.1⟩,
    h.inside, ⟨t, ⟨ta, tb⟩, nt⟩, ?_⟩
  intro x y cx ny e
  have yz : y ≠ z := by
    intro he
    subst y
    exact no ⟨x, cx, sym e⟩
  exact h.closed cx ⟨ny.1, ny.2, yz⟩ e

/-- Suppose C is one side of the cut a,b,z with a adjacent to b.
If z,c,w is another cut through a neighbour c of z in C, some side of
the latter cut is strictly smaller and is contained in C. -/
theorem Part.shrink (h : Part G (Away a b z) C) (tri : ThreeConnected G)
    (sym : Undirected G) (e : G a b) {c w : V}
    (cc : C c) (cut : ¬ Linked G (Away z c w)) :
    ∃ U, Part G (Away z c w) U ∧ ∀ x, U x → C x ∧ x ≠ c := by
  obtain ⟨_, p⟩ := partOfNotLinked cut
  obtain ⟨T, t, ta, tb⟩ := p.avoidEdge sym e
  have inner : ∀ x, T x → Away a b z x := by
    intro x tx
    exact ⟨fun k => ta (k ▸ tx), fun k => tb (k ▸ tx), (t.subset tx).1⟩
  have meet : ∃ x, T x ∧ C x := by
    apply Classical.byContradiction
    intro no
    obtain ⟨u, ⟨uz, _, uw⟩, nu⟩ := t.outside
    apply Part.notLinked (C := T) _ (tri.2 z w)
    refine ⟨fun _ p => ⟨(t.subset p).1, (t.subset p).2.2⟩,
      t.inside, ⟨u, ⟨uz, uw⟩, nu⟩, ?_⟩
    intro x y tx ny xy
    have yc : y ≠ c := by
      intro yc
      subst y
      exact no ⟨x, tx, h.closed cc (inner _ tx) (sym xy)⟩
    exact t.closed tx ⟨ny.1, yc, ny.2⟩ xy
  obtain ⟨u, pu, nu⟩ := t.outside
  refine ⟨fun x => T x ∧ C x, ?_, fun _ p => ⟨p.2, (t.subset p.1).2.1⟩⟩
  refine ⟨fun _ p => t.subset p.1, meet, ⟨u, pu, fun f => nu f.1⟩, ?_⟩
  intro x y hx py xy
  have ty := t.closed hx.1 py xy
  exact ⟨ty, h.closed hx.2 (inner _ ty) xy⟩


/-- The induction measure counts occurrences of candidate vertices.
It decreases even if a vertex occurs more than once in the enumeration. -/
private theorem contractBelow (sym : Undirected G) (tri : ThreeConnected G)
    (xs : List V) (e : G a b) (h : Part G (Away a b z) C)
    (covers : ∀ x, C x → x ∈ xs) : ∃ u v, Contractible G u v := by
  classical
  suffices ∀ n, ∀ (ys : List V), ys.length = n →
      ∀ i j k B, G i j → Part G (Away i j k) B → (∀ x, B x → x ∈ ys) →
      ∃ u v, Contractible G u v from this xs.length xs rfl a b z C e h covers
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro ys len i j k B ij part all
    obtain ⟨c, bc, kc⟩ := part.neighbour tri sym
    by_cases ok : ∀ w, Linked G (Away k c w)
    · exact ⟨k, c, kc, ok⟩
    obtain ⟨w, cut⟩ := Classical.not_forall.mp ok
    obtain ⟨U, p, sub⟩ := part.shrink tri sym ij bc cut
    let zs := ys.filter (fun x => decide (x ≠ c))
    have strict : zs.length < n := by
      rw [← len]
      exact List.length_filter_lt_length_iff_exists.mpr ⟨c, all _ bc, by simp⟩
    apply ih zs.length strict zs rfl k c w U kc p
    intro x ux
    obtain ⟨bx, nx⟩ := sub x ux
    exact List.mem_filter.mpr ⟨all x bx, by simp [nx]⟩

theorem existsContractible (sym : Undirected G) (tri : ThreeConnected G)
    (finite : Enumerated V) (hasEdge : ∃ x y, G x y) :
    ∃ x y, Contractible G x y := by
  obtain ⟨x, y, e⟩ := hasEdge
  by_cases ok : ∀ z, Linked G (Away x y z)
  · exact ⟨x, y, e, ok⟩
  obtain ⟨z, fail⟩ := Classical.not_forall.mp ok
  obtain ⟨C, p⟩ := partOfNotLinked fail
  obtain ⟨xs, all⟩ := finite
  exact contractBelow sym tri xs e p (fun x _ => all x)

/-- Rename vertices of a finite template before splitting. -/
structure VertexIso {I : Type u} {U : Type v} (F : Graph I) (H : Graph U)
    (f : I → U) : Prop where
  injective : ∀ ⦃x y⦄, f x = f y → x = y
  surjective : ∀ x, ∃ y, f y = x
  edge : ∀ x y, F x y ↔ H (f x) (f y)

theorem Split.reindex {U : Type v} {I : Type} {H : Graph U} {F : Graph I}
    {i : U} {f : U → V} {g : I → U}
    (s : Split H G i f b) (iso : VertexIso F H g) :
    ∃ j, g j = i ∧ Split F G j (fun x => f (g x)) b := by
  obtain ⟨j, rfl⟩ := iso.surjective i
  refine ⟨j, rfl, ?_⟩
  constructor
  · exact fun _ _ e => iso.injective (s.injective e)
  · exact fun x => s.outside _
  · intro x
    rcases s.cover x with h | ⟨y, eq⟩
    · exact .inl h
    obtain ⟨z, rfl⟩ := iso.surjective y
    exact .inr ⟨z, eq⟩
  · exact s.edge
  · intro x y nx ny
    exact (iso.edge x y).trans (s.away (fun e => nx (iso.injective e))
      (fun e => ny (iso.injective e)))
  · intro x nx
    exact (iso.edge j x).trans (s.star (fun e => nx (iso.injective e)))
  · obtain ⟨x, y, lhs, rhs, ne, p, q⟩ := s.left
    obtain ⟨x', rfl⟩ := iso.surjective x
    obtain ⟨y', rfl⟩ := iso.surjective y
    exact ⟨x', y', fun e => lhs (congrArg g e), fun e => rhs (congrArg g e),
      fun e => ne (congrArg g e), p, q⟩
  · obtain ⟨x, y, lhs, rhs, ne, p, q⟩ := s.right
    obtain ⟨x', rfl⟩ := iso.surjective x
    obtain ⟨y', rfl⟩ := iso.surjective y
    exact ⟨x', y', fun e => lhs (congrArg g e), fun e => rhs (congrArg g e),
      fun e => ne (congrArg g e), p, q⟩

end K33e
