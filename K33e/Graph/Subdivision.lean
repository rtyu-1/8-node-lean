import K33e.Graph.SplitCertificate

/-! An active edge can be replaced by a path with an internal vertex. -/

namespace K33e

universe u v
variable {I : Type u} {V : Type v} {H : Graph I} {G : Graph V}

/-- The new vertex is `none`. Both orientations of the old edge are deleted. -/
def subdivide (G : Graph V) (a b : V) : Graph (Option V)
  | none, none => False
  | none, some x | some x, none => x = a ∨ x = b
  | some x, some y => G x y ∧ ¬ ((x = a ∧ y = b) ∨ (x = b ∧ y = a))

instance {a b : V} [DecidableEq V] [DecidableRel G] : DecidableRel (subdivide G a b) :=
  fun x y => by cases x <;> cases y <;> simp only [subdivide] <;> infer_instance

theorem subdivide_sym (sym : Undirected G) (a b : V) : Undirected (subdivide G a b) := by
  intro x y e
  cases x <;> cases y
  · exact e
  · exact e
  · exact e
  · exact ⟨sym e.1, fun h => e.2 (h.elim (fun p => .inr p.symm) (fun p => .inl p.symm))⟩

theorem subdivide_swap (G : Graph V) (a b : V) : subdivide G b a = subdivide G a b := by
  funext x y
  apply propext
  cases x <;> cases y <;> simp only [subdivide] <;> grind

theorem VertexIso.subdivide_minor {f : I → V} (iso : VertexIso H G f) (a b : I) :
    Minor (subdivide H a b) (subdivide G (f a) (f b)) := by
  have inj : ∀ x y, Option.map f x = Option.map f y → x = y := by
    intro x y eq
    cases x <;> cases y
    · rfl
    · contradiction
    · contradiction
    · exact congrArg some (iso.injective (Option.some.inj eq))
  refine ⟨fun x y => y = Option.map f x, fun _ => ⟨_, rfl⟩,
    fun x y _ hx hy => inj x y (hx.symm.trans hy), ?_, ?_⟩
  · rintro _ _ _ rfl rfl
    exact .stay rfl
  · intro x y e
    refine ⟨_, _, rfl, rfl, ?_⟩
    cases x with
    | none =>
      cases y with
      | none => exact False.elim e
      | some => exact e.imp (congrArg f) (congrArg f)
    | some x =>
      cases y with
      | none => exact e.imp (congrArg f) (congrArg f)
      | some y =>
        refine ⟨(iso.edge x y).mp e.1, fun eq => e.2 ?_⟩
        exact eq.imp (fun h => ⟨iso.injective h.1, iso.injective h.2⟩)
          (fun h => ⟨iso.injective h.1, iso.injective h.2⟩)

end K33e
