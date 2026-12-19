import K33e.Graph.SmallGraphs

/-!
# Certificates for finite splits

`some x` denotes the old copy of vertex `x`. The additional vertex is
`none`. A lower bound on the two neighbour sets suffices for an obstruction.
To identify an allowed graph we check both sets exactly.
-/

namespace K33e.Split

universe u
variable {I : Type} {V : Type u} {H : Graph I} {G : Graph V} {i : I}
  {f : I → V} {b : V}

def copy (f : I → V) (b : V) : Option I → V
  | none => b
  | some x => f x

theorem copy_injective (s : Split H G i f b) {x y : Option I}
    (h : copy f b x = copy f b y) : x = y := by
  cases x <;> cases y
  · rfl
  · exact False.elim (s.outside _ h.symm)
  · exact False.elim (s.outside _ h)
  · exact congrArg some (s.injective h)

variable [DecidableEq I]

def diagram (H : Graph I) (i : I) (L R : List I) : Graph (Option I)
  | none, none => False
  | none, some x | some x, none => x = i ∨ x ∈ R
  | some x, some y =>
    if x = i then y ∈ L else if y = i then x ∈ L else H x y

instance [DecidableRel H] {L R : List I} : DecidableRel (diagram H i L R) :=
  fun x y => by cases x <;> cases y <;> simp only [diagram] <;> infer_instance

abbrev Covers (G : Graph V) (i : I) (f : I → V) (b : V) (L R : List I) :=
  (∀ x ∈ L, G (f i) (f x)) ∧ (∀ x ∈ R, G b (f x))

abbrev Exact (G : Graph V) (i : I) (f : I → V) (b : V) (L R : List I) :=
  (∀ x, G (f i) (f x) ↔ x ∈ L) ∧ (∀ x, G b (f x) ↔ x = i ∨ x ∈ R)

theorem lift_edge (s : Split H G i f b) (sym : Undirected G) {L R : List I}
    (h : Covers G i f b L R) {x y : Option I}
    (e : diagram H i L R x y) : G (copy f b x) (copy f b y) := by
  cases x with
  | none =>
    cases y with
    | none => exact False.elim e
    | some y =>
      rcases e with rfl | hy
      · exact sym s.edge
      · exact h.2 y hy
  | some x =>
    cases y with
    | none =>
      rcases e with rfl | hx
      · exact s.edge
      · exact sym (h.2 x hx)
    | some y =>
      simp only [diagram] at e
      split at e
      · subst x
        exact h.1 y e
      · split at e
        · subst y
          exact sym (h.1 x e)
        · exact (s.away (by assumption) (by assumption)).mp e

theorem match_edge (s : Split H G i f b) (sym : Undirected G) (loop : Loopless G)
    {L R : List I} (h : Exact G i f b L R) (x y : Option I) :
    diagram H i L R x y ↔ G (copy f b x) (copy f b y) := by
  have flip (x y : V) : G x y ↔ G y x := ⟨fun e => sym e, fun e => sym e⟩
  cases x with
  | none =>
    cases y with
    | none => exact ⟨False.elim, loop b⟩
    | some y => exact (h.2 y).symm
  | some x =>
    cases y with
    | none => exact (h.2 x).symm.trans (flip _ _)
    | some y =>
      simp only [diagram, copy]
      split
      · subst x
        exact (h.1 y).symm
      · split
        · subst y
          exact (h.1 x).symm.trans (flip _ _)
        · exact s.away (by assumption) (by assumption)

abbrev IsoCheck {T : Type} (F : Graph T) (D : Graph (Option I)) (m : T → Option I) :=
  (∀ x y, m x = m y → x = y) ∧ (∃ x, m x = none) ∧
  (∀ a, ∃ x, m x = some a) ∧ (∀ x y, F x y ↔ D (m x) (m y))

theorem identify {T : Type} {F : Graph T} (s : Split H G i f b)
    (sym : Undirected G) (loop : Loopless G) (L R : List I)
    (h : Exact G i f b L R) (m : T → Option I)
    (ok : IsoCheck F (diagram H i L R) m) : ∃ g, VertexIso F G g := by
  refine ⟨fun x => copy f b (m x), fun x y e => ok.1 x y (s.copy_injective e), ?_, ?_⟩
  · intro x
    rcases s.cover x with rfl | ⟨a, rfl⟩
    · obtain ⟨z, hz⟩ := ok.2.1
      exact ⟨z, congrArg (copy f _) hz⟩
    · obtain ⟨z, hz⟩ := ok.2.2.1 a
      exact ⟨z, congrArg (copy f b) hz⟩
  · exact fun x y => (ok.2.2.2 x y).trans (s.match_edge sym loop h _ _)

open Point

def shores {T : Type} (u v w a b c : T) : Point → T
  | pole true false => u
  | pole true true => v
  | mid false => w
  | pole false false => a
  | pole false true => b
  | mid true => c

instance (P : Point → Prop) [DecidablePred P] : Decidable (∀ x, P x) :=
  decidable_of_iff ((∀ a b, P (pole a b)) ∧ ∀ a, P (mid a)) (by
    constructor
    · intro h x
      cases x with
      | pole a b => exact h.1 a b
      | mid a => exact h.2 a
    · exact fun h => ⟨fun a b => h (pole a b), fun a => h (mid a)⟩)

instance (x : Point) : Decidable (isMid x) := by
  cases x <;> simp only [isMid] <;> infer_instance

instance (x y : Point) : Decidable (J x y) := by
  unfold J K33
  infer_instance

/-- A witness assigns the six points to distinct vertices. If p ≠ q, the
extra vertex q may be contracted into the assigned vertex p. -/
abbrev Check {T : Type} (D : Graph T) (m : Point → T) (p q : T) :=
  (∀ x y, m x = m y → x = y) ∧
  (p = q ∨ (D p q ∧ ∀ x, m x ≠ q)) ∧
  ∀ x y, J x y → D (m x) (m y) ∨ (m x = p ∧ D q (m y)) ∨ (m y = p ∧ D (m x) q)

omit [DecidableEq I] in
theorem Check.realize {T : Type} {D : Graph T} {m : Point → T} {p q : T}
    (ok : Check D m p q) (sym : Undirected G) {c : T → V}
    (inj : ∀ ⦃x y⦄, c x = c y → x = y)
    (lift : ∀ ⦃x y⦄, D x y → G (c x) (c y)) : Minor J G := by
  let own (x : Point) (z : V) := m x = p ∧ p ≠ q ∧ z = c q
  apply Expansion.minor (f := fun x => c (m x)) (own := own) _ sym
  constructor
  · exact fun _ _ e => ok.1 _ _ (inj e)
  · intro x y hy
    exact (ok.2.1.resolve_left hy.2.1).2 y (inj hy.2.2)
  · exact fun _ _ _ a c => ok.1 _ _ (a.1.trans c.1.symm)
  · intro x z hz
    refine Walk.hop (.inl rfl) (.inr hz) ?_
    rw [hz.2.2, hz.1]
    exact lift (ok.2.1.resolve_left hz.2.1).1
  · intro x y e
    rcases ok.2.2 x y e with g | ⟨hx, g⟩ | ⟨hy, g⟩
    · exact .inl (lift g)
    · by_cases eq : p = q
      · rw [hx, eq]
        exact .inl (lift g)
      · exact .inr (.inl ⟨_, ⟨hx, eq, rfl⟩, lift g⟩)
    · by_cases eq : p = q
      · rw [hy, eq]
        exact .inl (lift g)
      · exact .inr (.inr ⟨_, ⟨hy, eq, rfl⟩, sym (lift g)⟩)



theorem obstruction (s : Split H G i f b) (sym : Undirected G) (L R : List I)
    (h : Covers G i f b L R) (m : Point → Option I) (p q : Option I)
    (ok : Check (diagram H i L R) m p q) : Minor J G :=
  ok.realize sym (c := copy f b) (fun _ _ => s.copy_injective)
    (fun _ _ => s.lift_edge sym h)

/-- Exact assignments need only be checked on the old neighbours. -/
abbrev Assignment (G : Graph V) (i : I) (f : I → V) (b : V) (N L R : List I) :=
  (∀ x ∈ N, G (f i) (f x) ↔ x ∈ L) ∧ (∀ x ∈ N, G b (f x) ↔ x ∈ R)

theorem complete (s : Split H G i f b) (sym : Undirected G) (loop : Loopless G)
    {N L R : List I} (h : Assignment G i f b N L R)
    (ok : (∀ x, H i x ↔ x ∈ N) ∧ i ∉ N ∧ (∀ x ∈ L, x ∈ N) ∧ (∀ x ∈ R, x ∈ N)) :
    Exact G i f b L R := by
  obtain ⟨adj, hi, subL, subR⟩ := ok
  constructor
  · intro x
    by_cases hx : x ∈ N
    · exact h.1 x hx
    · refine ⟨fun he => ?_, fun hl => False.elim (hx (subL x hl))⟩
      by_cases eq : x = i
      · subst x
        exact False.elim (loop _ he)
      · exact False.elim (hx ((adj x).mp ((s.star eq).mpr (.inl he))))
  · intro x
    by_cases eq : x = i
    · subst x
      exact ⟨fun _ => .inl rfl, fun _ => sym s.edge⟩
    rw [or_iff_right eq]
    by_cases hx : x ∈ N
    · exact h.2 x hx
    · exact ⟨fun he => False.elim (hx ((adj x).mp ((s.star eq).mpr (.inr he)))),
        fun hr => False.elim (hx (subR x hr))⟩

abbrev Automorphism (H : Graph I) (g : I → I) :=
  (∀ x y, g x = g y → x = y) ∧ (∀ y, ∃ x, g x = y) ∧
    (∀ x y, H x y ↔ H (g x) (g y))

omit [DecidableEq I] in
theorem relabel (s : Split H G i f b) (j : I) (g : I → I) (hj : g j = i)
    (ok : Automorphism H g) : Split H G j (fun x => f (g x)) b := by
  have iso : VertexIso H H g := ⟨fun x y => ok.1 x y, ok.2.1, ok.2.2⟩
  obtain ⟨k, hk, t⟩ := s.reindex iso
  have eq := ok.1 k j (hk.trans hj.symm)
  exact eq ▸ t

end K33e.Split
