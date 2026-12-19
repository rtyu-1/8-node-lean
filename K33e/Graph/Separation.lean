import K33e.Graph.Minor

/-! Separators of order one and two. A side includes the boundary and
has at least one private vertex. Its torso keeps every old internal edge
and joins the two boundary vertices if they are distinct. -/
namespace K33e
universe u

variable {V : Type u} {G : Graph V} {a b : V} {L : V → Prop}

/-- Connectivity on the indicated vertex set. -/
def Linked {V : Type u} (G : Graph V) (P : V → Prop) :=
  ∀ ⦃x y⦄, P x → P y → Walk G P x y

def Connected {V : Type u} (G : Graph V) := Linked G (fun _ => True)

/-- Connectivity before and after deleting each vertex. This convention
retains isolated vertices and bridges as terminal small blocks. -/
def TwoConnected {V : Type u} (G : Graph V) :=
  Connected G ∧ ∀ z, Linked G (fun x => x ≠ z)

structure Side {V : Type u} (G : Graph V) (a b : V) (L : V → Prop) : Prop where
  left : L a
  right : L b
  inside : ∃ x, L x ∧ x ≠ a ∧ x ≠ b
  outside : ∃ x, ¬ L x
  boundary : ∀ ⦃x y⦄, G x y → L x → ¬ L y → x = a ∨ x = b

def other (L : V → Prop) (a b : V) := fun x => ¬ L x ∨ x = a ∨ x = b

theorem Side.otherSide (s : Side G a b L) (sym : Undirected G) :
    Side G a b (other L a b) := by
  constructor
  · exact .inr (.inl rfl)
  · exact .inr (.inr rfl)
  · obtain ⟨x, hx⟩ := s.outside
    exact ⟨x, .inl hx, fun e => hx (e.symm ▸ s.left), fun e => hx (e.symm ▸ s.right)⟩
  · obtain ⟨x, hx, xa, xb⟩ := s.inside
    exact ⟨x, fun h => h.elim (fun n => n hx) (fun t => t.elim xa xb)⟩
  · intro x y e hx hy
    rcases hx with nx | p
    · have ly : L y := Classical.byContradiction (fun h => hy (.inl h))
      exact False.elim (hy (.inr (s.boundary (sym e) ly nx)))
    · exact p

/-- The host type of a torso is exactly the selected side. -/
def torso {V : Type u} (G : Graph V) (a b : V) (L : V → Prop) : Graph (Subtype L) :=
  fun x y => G x.val y.val ∨
    (x.val = a ∨ x.val = b) ∧ (y.val = a ∨ y.val = b) ∧ x.val ≠ y.val

theorem torso_sym (sym : Undirected G) : Undirected (torso G a b L) := by
  intro x y e
  rcases e with g | ⟨i, j, n⟩
  · exact .inl (sym g)
  · exact .inr ⟨j, i, Ne.symm n⟩

theorem torso_simple (h : Loopless G) : Loopless (torso G a b L) :=
  fun x e => e.elim (h x.val) (fun p => p.2.2 rfl)

theorem Walk.firstHit {P : V → Prop} {x y : V} (w : Walk G P x y) :
    ¬ L x → Walk G (fun t => P t ∧ ¬ L t) x y ∨
      ∃ i j, Walk G (fun t => P t ∧ ¬ L t) x i ∧ G i j ∧ P j ∧ L j := by
  induction w with
  | stay p => exact fun n => .inl (.stay ⟨p, n⟩)
  | @hop x y px py e =>
    intro nx
    by_cases ly : L y
    · exact .inr ⟨x, y, .stay ⟨px, nx⟩, e, py, ly⟩
    · exact .inl (.hop ⟨px, nx⟩ ⟨py, ly⟩ e)
  | join _ _ ih₁ ih₂ =>
    intro nx
    rcases ih₁ nx with w₁ | early
    · rcases ih₂ w₁.ends.2.2 with w₂ | ⟨i, j, w₂, e, pj, lj⟩
      · exact .inl (.join w₁ w₂)
      · exact .inr ⟨i, j, .join w₁ w₂, e, pj, lj⟩
    · exact .inr early

theorem Walk.inComponent {P : V → Prop} {x y : V} (w : Walk G P x y) :
    Walk G (Walk G P x) x y := by
  suffices ∀ z, Walk G P z x → Walk G (Walk G P z) x y from
    this x (.stay w.ends.1)
  induction w with
  | stay _ => exact fun _ h => .stay h
  | hop px py e => exact fun _ h => .hop h (.join h (.hop px py e)) e
  | join w _ ih₁ ih₂ => exact fun z h => .join (ih₁ z h) (ih₂ z (.join h w))

theorem component_linked (sym : Undirected G) (P : V → Prop) (x : V) :
    Linked G (Walk G P x) :=
  fun _ _ p q => .join (p.inComponent.reverse sym) q.inComponent

/-- Each component outside L touches *both* poles. For one pole, follow
a path avoiding the other until the first entry into L. -/
theorem Side.externalEar (s : Side G a b L) (sym : Undirected G)
    (bi : TwoConnected G) (ab : a ≠ b) {x} (nx : ¬ L x) :
    Ear G a b (Walk G (fun z => ¬ L z) x) := by
  have touch : ∀ p q, L p → L q → p ≠ q →
      (∀ z, (z = a ∨ z = b) → z ≠ q → z = p) →
      ∃ y, Walk G (fun z => ¬ L z) x y ∧ G p y := by
    intro p q lp lq ne only
    have xq : x ≠ q := fun e => nx (e.symm ▸ lq)
    rcases (bi.2 q xq ne).firstHit nx with w | ⟨y, z, w, e, nz, lz⟩
    · exact False.elim (w.ends.2.2 lp)
    · have zp := only z (s.boundary (sym e) lz w.ends.2.2) nz
      subst z
      exact ⟨y, w.weaken (fun _ h => h.2), sym e⟩
  constructor
  · exact component_linked sym _ _
  · exact touch a b s.left s.right ab (fun _ t n => t.resolve_right n)
  · exact touch b a s.right s.left (Ne.symm ab) (fun _ t n => t.resolve_left n)

/-- A minor model for the torso, using only one chosen component of the
omitted side. The omitted side itself need not be connected. -/
theorem Side.torsoMinor (s : Side G a b L) (sym : Undirected G)
    (supply : a ≠ b → TwoConnected G) : Minor (torso G a b L) G := by
  obtain ⟨r, nr⟩ := s.outside
  let D : V → Prop := Walk G (fun z => ¬ L z) r
  have ear : a ≠ b → Ear G a b D := fun ne => s.externalEar sym (supply ne) ne nr
  let own := fun (x : Subtype L) z => x.val = a ∧ D z ∧ a ≠ b
  apply Expansion.minor (f := Subtype.val) (own := own) _ sym
  constructor
  · intro i j e; exact Subtype.ext e
  · intro i j h; exact h.2.1.ends.2 j.property
  · intro i j z hi hj; exact Subtype.ext (hi.1.trans hj.1.symm)
  · intro i z hz
    obtain ⟨eq, dz, ne⟩ := hz
    obtain ⟨y, dy, e⟩ := (ear ne).left
    have iy : G i.val y := eq.symm ▸ e
    exact .join (.hop (.inl rfl) (.inr ⟨eq, dy, ne⟩) iy)
      (((ear ne).connected dy dz).weaken fun _ d => .inr ⟨eq, d, ne⟩)
  · intro i j e
    rcases e with g | ⟨p, q, neq⟩
    · exact .inl g
    have ne : a ≠ b := by
      intro h
      apply neq
      exact (p.elim id (fun t => t.trans h.symm)).trans
        (q.elim id (fun t => t.trans h.symm)).symm
    obtain ⟨z, dz, f⟩ := (ear ne).right
    rcases p with ia | ib <;> rcases q with ja | jb
    · exact False.elim (neq (ia.trans ja.symm))
    · exact .inr (.inl ⟨z, ⟨ia, dz, ne⟩, jb.symm ▸ sym f⟩)
    · exact .inr (.inr ⟨z, ⟨ja, dz, ne⟩, ib.symm ▸ sym f⟩)
    · exact False.elim (neq (ib.trans jb.symm))

/-! Project excursions outside a side to a surviving boundary vertex.
One boundary vertex is enough even if an internal vertex is deleted. -/

theorem Side.project (s : Side G a b L) (sym : Undirected G)
    {P : V → Prop} (r : V) (hr : r = a ∨ r = b) (pr : P r)
    {x y : Subtype L} (w : Walk G P x.val y.val) :
    Walk (torso G a b L) (fun t => P t.val) x y := by
  classical
  have lr : L r := hr.elim (fun e => e.symm ▸ s.left) (fun e => e.symm ▸ s.right)
  let f : V → Subtype L := fun z => if h : L z then ⟨z,h⟩ else ⟨r,lr⟩
  have keep : ∀ z, L z → (f z).val = z := by
    intro z h; simp [f, h]
  have collapse : ∀ z, ¬ L z → (f z).val = r := by
    intro z h; simp [f, h]
  have vert : ∀ z, P z → P (f z).val := by
    intro z p
    by_cases h : L z
    · rw [keep z h]; exact p
    · rw [collapse z h]; exact pr
  have edge : ∀ z t, P z → P t → G z t →
      Walk (torso G a b L) (fun y => P y.val) (f z) (f t) := by
    intro z t p q e
    by_cases n : (f z).val = (f t).val
    · rw [← (show f z = f t from Subtype.ext n)]
      exact .stay (vert z p)
    refine .hop (vert z p) (vert t q) ?_
    by_cases l : L z <;> by_cases m : L t
    · exact .inl (by rw [keep z l, keep t m]; exact e)
    · exact .inr ⟨by rw [keep z l]; exact s.boundary e l m,
        by rw [collapse t m]; exact hr, n⟩
    · exact .inr ⟨by rw [collapse z l]; exact hr,
        by rw [keep t m]; exact s.boundary (sym e) m l, n⟩
    · exact False.elim (n ((collapse z l).trans (collapse t m).symm))
  have projected := w.project (H := torso G a b L) (R := fun t => P t.val) f vert edge
  have idL : ∀ z : Subtype L, f z.val = z := fun z => Subtype.ext (keep _ z.property)
  rwa [idL x, idL y] at projected

theorem Side.connected (s : Side G a b L) (sym : Undirected G)
    (conn : Connected G) : Connected (torso G a b L) := by
  intro x y _ _
  exact s.project sym (P := fun _ => True) a (.inl rfl) trivial (conn trivial trivial)

theorem Side.twoConnected (s : Side G a b L) (sym : Undirected G)
    (bi : TwoConnected G) (ab : a ≠ b) : TwoConnected (torso G a b L) := by
  refine ⟨s.connected sym bi.1, ?_⟩
  intro z x y hx hy
  have w : Walk G (fun t => t ≠ z.val) x.val y.val :=
    bi.2 z.val (fun e => hx (Subtype.ext e)) (fun e => hy (Subtype.ext e))
  have choose : ∃ r, (r = a ∨ r = b) ∧ r ≠ z.val := by
    by_cases az : a = z.val
    · exact ⟨b, .inr rfl, fun e => ab (az.trans e.symm)⟩
    · exact ⟨a, .inl rfl, az⟩
  obtain ⟨r, pole, survives⟩ := choose
  exact (s.project sym (x := x) (y := y) r pole survives w).weaken
    (fun _ h e => h (congrArg Subtype.val e))

theorem Side.jFree (s : Side G a b L) (sym : Undirected G)
    (supply : a ≠ b → TwoConnected G) (free : JFree G) :
    JFree (torso G a b L) := free.ofMinor (s.torsoMinor sym supply)

end K33e
