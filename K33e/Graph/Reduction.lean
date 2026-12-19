import K33e.Graph.Contraction

/-! Contracting an edge, lifting the result to a vertex split, and a
classification induction principle for all finite 3-connected graphs. -/
namespace K33e

universe u
variable {V : Type u} {G : Graph V} {a b : V}

abbrev Drop (b : V) := {x // x ≠ b}

/-- Merge b into a and discard loops and duplicate edges. -/
def contract {V : Type u} (G : Graph V) (a b : V) : Graph (Drop b) :=
  fun x y => x.val ≠ y.val ∧ (G x.val y.val ∨
    (x.val = a ∧ G b y.val) ∨ (y.val = a ∧ G x.val b))

theorem contract_sym (sym : Undirected G) : Undirected (contract G a b) := by
  rintro x y ⟨ne, h⟩
  refine ⟨Ne.symm ne, ?_⟩
  rcases h with e | ⟨p, e⟩ | ⟨p, e⟩
  · exact .inl (sym e)
  · exact .inr (.inr ⟨p, sym e⟩)
  · exact .inr (.inl ⟨p, sym e⟩)

theorem contract_simple : Loopless (contract G a b) := fun _ e => e.1 rfl

theorem contract_minor (sym : Undirected G) (ab : G a b) :
    Minor (contract G a b) G := by
  let own := fun (x : Drop b) (z : V) => x.val = a ∧ z = b
  apply Expansion.minor (f := Subtype.val) (own := own) _ sym
  constructor
  · exact fun _ _ e => Subtype.ext e
  · exact fun _ y h => y.property h.2
  · exact fun _ _ _ h k => Subtype.ext (h.1.trans k.1.symm)
  · intro x z h
    exact .hop (.inl rfl) (.inr h) (by rw [h.1, h.2]; exact ab)
  · rintro x y ⟨_, g | ⟨p, q⟩ | ⟨p, q⟩⟩
    · exact .inl g
    · exact .inr (.inl ⟨b, ⟨p, rfl⟩, q⟩)
    · exact .inr (.inr ⟨b, ⟨p, rfl⟩, sym q⟩)

private theorem contract_walk (ab : a ≠ b) {P : V → Prop} {Q : Drop b → Prop}
    {x y : Drop b} (w : Walk G P x.val y.val)
    (keep : ∀ t : Drop b, P t.val → Q t) (merge : P b → Q ⟨a, ab⟩) :
    Walk (contract G a b) Q x y := by
  classical
  let f : V → Drop b := fun z => if h : z ≠ b then ⟨z,h⟩ else ⟨a,ab⟩
  have fb : f b = ⟨a,ab⟩ := by simp [f]
  have fix : ∀ z (h : z ≠ b), f z = ⟨z,h⟩ := by
    intro z h; simp [f, h]
  have vert : ∀ z, P z → Q (f z) := by
    intro z p
    by_cases h : z = b
    · subst z; rw [fb]; exact merge p
    · rw [fix z h]; exact keep _ p
  have edge : ∀ z t, P z → P t → G z t →
      Walk (contract G a b) Q (f z) (f t) := by
    intro z t p q e
    by_cases n : (f z).val = (f t).val
    · rw [← (show f z = f t from Subtype.ext n)]
      exact .stay (vert z p)
    refine .hop (vert z p) (vert t q) ⟨n, ?_⟩
    by_cases l : z = b <;> by_cases m : t = b
    · subst z; subst t; exact False.elim (n rfl)
    · subst z; rw [fb, fix t m]; exact .inr (.inl ⟨rfl, e⟩)
    · subst t; rw [fb, fix z l]; exact .inr (.inr ⟨rfl, e⟩)
    · rw [fix z l, fix t m]; exact .inl e
  have projected := w.project f vert edge
  rwa [fix _ x.property, fix _ y.property] at projected

private theorem contract_pair (tri : ThreeConnected G) (ab : a ≠ b)
    (c : Contractible G a b) (i j : Drop b) :
    Linked (contract G a b) (fun x => x ≠ i ∧ x ≠ j) := by
  intro x y px py
  have ne : ∀ t : Drop b, t ≠ i ∧ t ≠ j → t.val ≠ i.val ∧ t.val ≠ j.val :=
    fun _ p => ⟨fun e => p.1 (Subtype.ext e), fun e => p.2 (Subtype.ext e)⟩
  have neq : ∀ t : Drop b, t.val ≠ i.val ∧ t.val ≠ j.val → t ≠ i ∧ t ≠ j :=
    fun _ p => ⟨fun e => p.1 (congrArg Subtype.val e), fun e => p.2 (congrArg Subtype.val e)⟩
  by_cases ia : i.val = a
  · have w := c.2 j.val (x := x.val) (y := y.val)
      ⟨fun e => (ne _ px).1 (e.trans ia.symm), x.property, (ne _ px).2⟩
      ⟨fun e => (ne _ py).1 (e.trans ia.symm), y.property, (ne _ py).2⟩
    exact contract_walk ab w
      (fun t p => neq t ⟨fun e => p.1 (e.trans ia), p.2.2⟩)
      (fun p => False.elim (p.2.1 rfl))
  by_cases ja : j.val = a
  · have w := c.2 i.val (x := x.val) (y := y.val)
      ⟨fun e => (ne _ px).2 (e.trans ja.symm), x.property, (ne _ px).1⟩
      ⟨fun e => (ne _ py).2 (e.trans ja.symm), y.property, (ne _ py).1⟩
    exact contract_walk ab w
      (fun t p => neq t ⟨p.2.2, fun e => p.1 (e.trans ja)⟩)
      (fun p => False.elim (p.2.1 rfl))
  exact contract_walk ab (tri.2 i.val j.val (ne _ px) (ne _ py)) neq
    (fun _ => neq _ ⟨Ne.symm ia, Ne.symm ja⟩)

theorem Contractible.threeConnected (c : Contractible G a b)
    (simple : Loopless G) (tri : ThreeConnected G) :
    ThreeConnected (contract G a b) := by
  have ab : a ≠ b := fun e => simple a (e.symm ▸ c.1)
  refine ⟨⟨?_, ?_⟩, contract_pair tri ab c⟩
  · intro x y _ _
    exact contract_walk ab (tri.1.1 trivial trivial) (fun _ _ => trivial) (fun _ => trivial)
  · intro z x y nx ny
    exact (contract_pair tri ab c z z ⟨nx, nx⟩ ⟨ny, ny⟩).weaken (fun _ h => h.1)


theorem fresh (large : ¬ AtMost V 4) (a b c d : V) :
    ∃ x, x ≠ a ∧ x ≠ b ∧ x ≠ c ∧ x ≠ d := by
  apply Classical.byContradiction
  intro no
  apply large
  refine ⟨[a,b,c,d], Nat.le_refl _, ?_⟩
  intro x
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  apply Classical.byContradiction
  intro n
  exact no ⟨x, fun p => n (.inl p), fun p => n (.inr (.inl p)),
    fun p => n (.inr (.inr (.inl p))), fun p => n (.inr (.inr (.inr p)))⟩

theorem ThreeConnected.neighbour (tri : ThreeConnected G) (large : ¬ AtMost V 4)
    {x a b : V} (xa : x ≠ a) (xb : x ≠ b) :
    ∃ y, y ≠ a ∧ y ≠ b ∧ y ≠ x ∧ G x y := by
  obtain ⟨z, za, zb, zx, _⟩ := fresh large a b x x
  apply Classical.byContradiction
  intro no
  apply Part.notLinked (C := fun y => y = x) _ (tri.2 a b)
  refine ⟨?_, ⟨x, rfl⟩, ⟨z, ⟨za, zb⟩, zx⟩, ?_⟩
  · rintro t rfl; exact ⟨xa, xb⟩
  · rintro t y rfl p e
    exact Classical.byContradiction fun neq => no ⟨y, p.1, p.2, neq, e⟩

theorem ThreeConnected.twoOther (tri : ThreeConnected G) (large : ¬ AtMost V 4)
    (ab : a ≠ b) :
    ∃ x y, x ≠ a ∧ x ≠ b ∧ y ≠ a ∧ y ≠ b ∧ x ≠ y ∧ G a x ∧ G a y := by
  obtain ⟨x, xb, _, xa, ax⟩ := tri.neighbour large ab ab
  obtain ⟨y, yb, yx, ya, ay⟩ := tri.neighbour large ab (Ne.symm xa)
  exact ⟨x, y, xa, xb, ya, yb, Ne.symm yx, ax, ay⟩

theorem contract_split (tri : ThreeConnected G) (simple : Loopless G)
    (large : ¬ AtMost V 4) (e : G a b) :
    ∃ i, Split (contract G a b) G i Subtype.val b := by
  have ab : a ≠ b := fun k => simple a (k.symm ▸ e)
  let i : Drop b := ⟨a, ab⟩
  have ne : ∀ t : Drop b, t ≠ i → t.val ≠ a :=
    fun _ h k => h (Subtype.ext k)
  refine ⟨i, ?_⟩
  constructor
  · exact fun _ _ k => Subtype.ext k
  · exact fun x => x.property
  · intro x
    by_cases h : x = b
    · exact .inl h
    · exact .inr ⟨⟨x, h⟩, rfl⟩
  · exact e
  · intro x y nx ny
    constructor
    · rintro ⟨_, g | ⟨p, _⟩ | ⟨p, _⟩⟩
      · exact g
      · exact False.elim (ne _ nx p)
      · exact False.elim (ne _ ny p)
    · intro g
      exact ⟨fun k => simple _ (k ▸ g), .inl g⟩
  · intro x nx
    constructor
    · rintro ⟨_, g | ⟨_, g⟩ | ⟨p, _⟩⟩
      · exact .inl g
      · exact .inr g
      · exact False.elim (ne _ nx p)
    · intro g
      refine ⟨Ne.symm (ne _ nx), ?_⟩
      exact g.elim Or.inl (fun p => .inr (.inl ⟨rfl, p⟩))
  · obtain ⟨x, y, xa, xb, ya, yb, xy, ax, ay⟩ := tri.twoOther large ab
    exact ⟨⟨x, xb⟩, ⟨y, yb⟩, fun k => xa (congrArg Subtype.val k),
      fun k => ya (congrArg Subtype.val k), fun k => xy (congrArg Subtype.val k), ax, ay⟩
  · obtain ⟨x, y, xb, xa, yb, ya, xy, bx, by'⟩ := tri.twoOther large (Ne.symm ab)
    exact ⟨⟨x, xb⟩, ⟨y, yb⟩, fun k => xa (congrArg Subtype.val k),
      fun k => ya (congrArg Subtype.val k), fun k => xy (congrArg Subtype.val k), bx, by'⟩

/-- Induction along actual edge contractions. A proof on graphs of at
most four vertices and a proof for a single vertex split suffice. -/
theorem splitInduction (P : {V : Type u} → Graph V → Prop)
    (base : ∀ {V : Type u} {G : Graph V}, AtMost V 4 → Undirected G → Loopless G →
      ThreeConnected G → JFree G → P G)
    (step : ∀ {U V : Type u} {H : Graph U} {G : Graph V} {i : U} {f : U → V} {b : V},
      Split H G i f b → Enumerated U → Undirected H → Loopless H → ThreeConnected H →
      JFree H → P H → ¬ AtMost V 4 → Enumerated V → Undirected G → Loopless G → ThreeConnected G →
      JFree G → P G)
    (finite : Enumerated V) (sym : Undirected G) (simple : Loopless G)
    (tri : ThreeConnected G) (free : JFree G) : P G := by
  obtain ⟨xs, all⟩ := finite
  suffices ∀ n, ∀ {U : Type u} {H : Graph U} (ys : List U), ys.length = n →
      (∀ y, y ∈ ys) → Undirected H → Loopless H → ThreeConnected H → JFree H → P H from
    this _ xs rfl all sym simple tri free
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro U H ys len covers sy lp tr fr
    by_cases small : AtMost U 4
    · exact base small sy lp tr fr
    have nonempty : ∃ z : U, True := by
      apply Classical.byContradiction
      intro no
      exact small ⟨[], Nat.zero_le _, fun z => False.elim (no ⟨z, trivial⟩)⟩
    obtain ⟨z, _⟩ := nonempty
    obtain ⟨t, tz, _⟩ := fresh small z z z z
    obtain ⟨r, _, _, _, e⟩ := tr.neighbour small tz tz
    obtain ⟨x, y, c⟩ := existsContractible sy tr ⟨ys, covers⟩ ⟨t, r, e⟩
    obtain ⟨zs, lt, allz⟩ := enumerate_side (fun v => v ≠ y)
      ⟨y, fun p => p rfl⟩ ys covers
    have st := c.threeConnected lp tr
    have sf := fr.ofMinor (contract_minor sy c.1)
    have ss : Undirected (contract H x y) := contract_sym sy
    have induct := ih zs.length (len ▸ lt) zs rfl allz ss contract_simple st sf
    obtain ⟨_, s⟩ := contract_split tr lp small c.1
    exact step s ⟨zs, allz⟩ ss contract_simple st sf induct small ⟨ys, covers⟩ sy lp tr fr

end K33e
