/-! Branch-set minors and the precise six-vertex obstruction K₃,₃ minus one edge.

The relations in this file do not require a particular numbering of vertices.
Undirected supply graphs store both orientations of every edge. -/
namespace K33e

universe u v w

abbrev Graph (V : Type u) := V → V → Prop
def Undirected {V : Type u} (G : Graph V) := ∀ ⦃x y⦄, G x y → G y x
def Loopless {V : Type u} (G : Graph V) := ∀ x, ¬ G x x

/-- A finite walk all of whose vertices, including both ends, satisfy P. -/
inductive Walk {V : Type u} (G : Graph V) (P : V → Prop) : V → V → Prop where
  | stay {x} : P x → Walk G P x x
  | hop {x y} : P x → P y → G x y → Walk G P x y
  | join {x y z} : Walk G P x y → Walk G P y z → Walk G P x z

variable {I : Type u} {U : Type v} {V : Type w}
variable {G : Graph V} {H : Graph U} {K : Graph I}

namespace Walk

variable {P Q : V → Prop} {x y : V}

theorem ends (h : Walk G P x y) : P x ∧ P y := by
  induction h with
  | stay a => exact ⟨a, a⟩
  | hop a b _ => exact ⟨a, b⟩
  | join _ _ a b => exact ⟨a.1, b.2⟩

theorem weaken (h : Walk G P x y) (incl : ∀ z, P z → Q z) : Walk G Q x y := by
  induction h with
  | stay a => exact .stay (incl _ a)
  | hop a b e => exact .hop (incl _ a) (incl _ b) e
  | join _ _ a b => exact .join a b

theorem reverse (h : Walk G P x y) (sym : Undirected G) : Walk G P y x := by
  induction h with
  | stay a => exact .stay a
  | hop a b e => exact .hop b a (sym e)
  | join _ _ a b => exact .join b a

/-- Each old edge can be replaced by any walk, possibly constant. -/
theorem project {R : U → Prop} (h : Walk G P x y) (f : V → U)
    (onVerts : ∀ z, P z → R (f z))
    (onEdges : ∀ z t, P z → P t → G z t → Walk H R (f z) (f t)) :
    Walk H R (f x) (f y) := by
  induction h with
  | stay a => exact .stay (onVerts _ a)
  | hop a b e => exact onEdges _ _ a b e
  | join _ _ a b => exact .join a b

end Walk

/-- Branch sets must each be nonempty and connected, and be disjoint from
every other set. Only edges of the target graph need to be realized. -/
structure Model {A : Type u} {B : Type v} (F : Graph A) (D : Graph B)
    (blocks : A → B → Prop) : Prop where
  inhabited : ∀ i, ∃ x, blocks i x
  separate : ∀ ⦃i j x⦄, blocks i x → blocks j x → i = j
  connected : ∀ ⦃i x y⦄, blocks i x → blocks i y → Walk D (blocks i) x y
  adjacent : ∀ ⦃i j⦄, F i j → ∃ x y, blocks i x ∧ blocks j y ∧ D x y

def Minor {A : Type u} {B : Type v} (F : Graph A) (D : Graph B) :=
  ∃ blocks, Model F D blocks

theorem Model.liftWalk {B : U → V → Prop} (m : Model H G B)
    {P : U → Prop} {i j : U} (h : Walk H P i j) :
    ∀ ⦃x y⦄, B i x → B j y → Walk G (fun z => ∃ k, P k ∧ B k z) x y := by
  induction h with
  | @stay i pi =>
      intro x y hx hy
      exact (m.connected hx hy).weaken fun _ hz => ⟨i, pi, hz⟩
  | @hop i j pi pj e =>
      intro x y hx hy
      obtain ⟨a, b, ha, hb, f⟩ := m.adjacent e
      apply Walk.join (y := a)
      · exact (m.connected hx ha).weaken fun _ hz => ⟨i, pi, hz⟩
      apply Walk.join (y := b)
      · exact .hop ⟨i, pi, ha⟩ ⟨j, pj, hb⟩ f
      exact (m.connected hb hy).weaken fun _ hz => ⟨j, pj, hz⟩
  | @join i j k _ _ left right =>
      intro x y hx hy
      obtain ⟨z, hz⟩ := m.inhabited j
      exact .join (left hx hz) (right hz hy)

theorem Minor.trans (a : Minor K H) (b : Minor H G) : Minor K G := by
  obtain ⟨A, ma⟩ := a
  obtain ⟨B, mb⟩ := b
  refine ⟨fun i x => ∃ j, A i j ∧ B j x, ?_⟩
  constructor
  · intro i
    obtain ⟨j, hj⟩ := ma.inhabited i
    obtain ⟨x, hx⟩ := mb.inhabited j
    exact ⟨x, j, hj, hx⟩
  · rintro i k x ⟨j, a₁, b₁⟩ ⟨l, a₂, b₂⟩
    have e : j = l := mb.separate b₁ b₂
    subst l
    exact ma.separate a₁ a₂
  · rintro i x y ⟨j, a₁, b₁⟩ ⟨l, a₂, b₂⟩
    exact mb.liftWalk (ma.connected a₁ a₂) b₁ b₂
  · intro i k e
    obtain ⟨j, l, hj, hl, f⟩ := ma.adjacent e
    obtain ⟨x, y, hx, hy, g⟩ := mb.adjacent f
    exact ⟨x, y, ⟨j, hj, hx⟩, ⟨l, hl, hy⟩, g⟩

/-- Allocate each nontrivial replacement path's interior to one of its
endpoints. Different paths with the same owner may even overlap. -/
structure Expansion {A : Type u} {B : Type v} (F : Graph A) (D : Graph B)
    (f : A → B) (own : A → B → Prop) : Prop where
  injective : ∀ ⦃i j⦄, f i = f j → i = j
  outside : ∀ i j, ¬ own i (f j)
  unique : ∀ ⦃i j x⦄, own i x → own j x → i = j
  access : ∀ ⦃i x⦄, own i x → Walk D (fun z => z = f i ∨ own i z) (f i) x
  link : ∀ ⦃i j⦄, F i j → D (f i) (f j) ∨
         (∃ x, own i x ∧ D x (f j)) ∨ (∃ y, own j y ∧ D y (f i))

theorem Expansion.minor {f : U → V} {own : U → V → Prop}
    (ex : Expansion H G f own) (sym : Undirected G) : Minor H G := by
  let B := fun i x => x = f i ∨ own i x
  have reach : ∀ i x, B i x → Walk G (B i) (f i) x := by
    intro i x hx
    rcases hx with rfl | a
    · exact .stay (.inl rfl)
    · exact ex.access a
  refine ⟨B, ?_⟩
  constructor
  · intro i; exact ⟨f i, .inl rfl⟩
  · intro i j x hi hj
    rcases hi with eq | a <;> rcases hj with eq' | b
    · exact ex.injective (eq.symm.trans eq')
    · subst x; exact False.elim (ex.outside j i b)
    · subst x; exact False.elim (ex.outside i j a)
    · exact ex.unique a b
  · intro i x y hx hy
    exact .join ((reach i x hx).reverse sym) (reach i y hy)
  · intro i j h
    rcases ex.link h with e | ⟨x, a, e⟩ | ⟨y, b, e⟩
    · exact ⟨f i, f j, .inl rfl, .inl rfl, e⟩
    · exact ⟨x, f j, .inr a, .inl rfl, e⟩
    · exact ⟨f i, y, .inl rfl, .inr b, sym e⟩

/-- The shores are {pole true 0, pole true 1, mid false} and its complement.
The only missing cross pair is the pair of midpoints. -/
inductive Point where
  | pole (side index : Bool)
  | mid (side : Bool)
  deriving DecidableEq

def shore : Point → Bool
  | .pole s _ => s
  | .mid s => !s

def K33 : Graph Point := fun x y => shore x ≠ shore y
def isMid : Point → Prop
  | .mid _ => True
  | .pole _ _ => False
def J : Graph Point := fun x y => K33 x y ∧ ¬ (isMid x ∧ isMid y)
def JFree {A : Type u} (F : Graph A) := ¬ Minor J F

theorem JFree.ofMinor (h : JFree G) (m : Minor H G) : JFree H :=
  fun j => h (j.trans m)

def splitK4 : Graph Point
  | .pole s _, .pole t _ => s ≠ t
  | .pole s _, .mid t => s = t
  | .mid s, .pole t _ => s = t
  | .mid _, .mid _ => False

theorem J_iff_splitK4 (x y : Point) : J x y ↔ splitK4 x y := by
  cases x with
  | pole s i =>
    cases y with
    | pole t j => simp [splitK4, J, K33, isMid, shore]
    | mid t => cases s <;> cases t <;> simp [splitK4, J, K33, isMid, shore]
  | mid s =>
    cases y with
    | pole t j => cases s <;> cases t <;> simp [splitK4, J, K33, isMid, shore]
    | mid t => simp [splitK4, J, isMid]

/-- A connected set touching both ends supplies an external replacement.
The caller specifies the excluded vertices through the predicate D. -/
structure Ear {A : Type u} (F : Graph A) (a b : A) (D : A → Prop) : Prop where
  connected : ∀ ⦃x y⦄, D x → D y → Walk F D x y
  left : ∃ x, D x ∧ F a x
  right : ∃ x, D x ∧ F b x

theorem oppositeEars_J (sym : Undirected G)
    (corner : Bool → Bool → V) (D : Bool → V → Prop)
    (inj : ∀ ⦃s i t j⦄, corner s i = corner t j → s = t ∧ i = j)
    (outside : ∀ s t i, ¬ D s (corner t i))
    (disjoint : ∀ ⦃s t x⦄, D s x → D t x → s = t)
    (cross : ∀ i j, G (corner true i) (corner false j))
    (paths : ∀ s, Ear G (corner s true) (corner s false) (D s)) :
    Minor J G := by
  let B : Point → V → Prop := fun p x =>
    match p with
    | .pole s i => x = corner s i
    | .mid s => D s x
  have touch : ∀ s i, ∃ x, D s x ∧ G (corner s i) x := by
    intro s i
    cases i with
    | false => exact (paths s).right
    | true => exact (paths s).left
  refine ⟨B, ?_⟩
  constructor
  · intro p
    cases p with
    | pole s i => exact ⟨corner s i, rfl⟩
    | mid s => obtain ⟨x, h, _⟩ := (paths s).left; exact ⟨x, h⟩
  · intro p q x a b
    cases p with
    | pole s i =>
      cases q with
      | pole t j =>
        obtain ⟨rfl, rfl⟩ := inj ((show x = corner s i from a).symm.trans b)
        rfl
      | mid t => exact False.elim (outside t s i ((show x = corner s i from a) ▸ b))
    | mid s =>
      cases q with
      | pole t j => exact False.elim (outside s t j ((show x = corner t j from b) ▸ a))
      | mid t => exact congrArg Point.mid (disjoint a b)
  · intro p x y a b
    cases p with
    | pole s i =>
      change x = corner s i at a
      change y = corner s i at b
      subst x; subst y
      exact .stay rfl
    | mid s => exact (paths s).connected a b
  · intro p q h
    have pq := (J_iff_splitK4 p q).mp h
    cases p with
    | pole s i =>
      cases q with
      | pole t j =>
        change s ≠ t at pq
        refine ⟨corner s i, corner t j, rfl, rfl, ?_⟩
        cases s <;> cases t
        · exact False.elim (pq rfl)
        · exact sym (cross j i)
        · exact cross i j
        · exact False.elim (pq rfl)
      | mid t =>
        change s = t at pq
        subst t
        obtain ⟨x, hx, e⟩ := touch s i
        exact ⟨corner s i, x, rfl, hx, e⟩
    | mid s =>
      cases q with
      | pole t j =>
        change s = t at pq
        subst t
        obtain ⟨x, hx, e⟩ := touch s j
        exact ⟨x, corner s j, hx, rfl, sym e⟩
      | mid t => exact False.elim pq

end K33e
