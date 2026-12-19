import K33e.Graph.Separation

/-! Finite cardinal descent and vertex separators. -/
namespace K33e

universe u
variable {V : Type u} {G : Graph V} {P C : V → Prop}

/-- The deletion convention also permits small complete graphs. -/
def ThreeConnected {V : Type u} (G : Graph V) :=
  TwoConnected G ∧ ∀ a b, Linked G (fun x => x ≠ a ∧ x ≠ b)

/-- A finite enumeration, with no requirement on repetition or order. -/
def Enumerated (V : Type u) := ∃ xs : List V, ∀ x, x ∈ xs

def AtMost (V : Type u) (k : Nat) :=
  ∃ xs : List V, xs.length ≤ k ∧ ∀ x, x ∈ xs

private theorem filter_shorter {U : Type u} (f : V → Option U)
    (xs : List V) (x : V) (hx : x ∈ xs) (noneAt : f x = none) :
    (xs.filterMap f).length < xs.length := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rcases List.mem_cons.mp hx with rfl | hy
    · rw [List.filterMap_cons_none noneAt]
      exact Nat.lt_succ_of_le (List.length_filterMap_le _ _)
    · cases h : f y with
      | none =>
        rw [List.filterMap_cons_none h]
        exact Nat.lt_succ_of_le (List.length_filterMap_le _ _)
      | some z =>
        rw [List.filterMap_cons_some h]
        exact Nat.succ_lt_succ (ih hy)

theorem enumerate_side (P : V → Prop) (omits : ∃ x, ¬ P x)
    (xs : List V) (all : ∀ x, x ∈ xs) :
    ∃ ys : List (Subtype P), ys.length < xs.length ∧ ∀ x, x ∈ ys := by
  classical
  let f : V → Option (Subtype P) := fun x => if h : P x then some ⟨x, h⟩ else none
  refine ⟨xs.filterMap f, ?_, ?_⟩
  · obtain ⟨x, hx⟩ := omits
    exact filter_shorter f xs x (all x) (by simp [f, hx])
  · intro x
    exact List.mem_filterMap.mpr ⟨x.val, all _, by simp [f, x.property]⟩

/-- A nonempty union of components of G[P], with nonempty complement in P. -/
structure Part {V : Type u} (G : Graph V) (P C : V → Prop) : Prop where
  subset : ∀ ⦃x⦄, C x → P x
  inside : ∃ x, C x
  outside : ∃ y, P y ∧ ¬ C y
  closed : ∀ ⦃x y⦄, C x → P y → G x y → C y

theorem Part.notLinked (h : Part G P C) : ¬ Linked G P := by
  intro linked
  obtain ⟨x, cx⟩ := h.inside
  obtain ⟨y, py, ny⟩ := h.outside
  have step : ∀ ⦃s t⦄, Walk G P s t → C s → C t := by
    intro s t w
    induction w with
    | stay _ => exact id
    | hop _ q e => exact fun a => h.closed a q e
    | join _ _ ih jk => exact fun a => jk (ih a)
  exact ny (step (linked (h.subset cx) py) cx)

theorem partOfNotLinked (h : ¬ Linked G P) : ∃ C, Part G P C := by
  apply Classical.byContradiction
  intro no
  apply h
  intro x y px py
  apply Classical.byContradiction
  intro w
  exact no ⟨Walk G P x, fun _ h => h.ends.2, ⟨x, .stay px⟩, ⟨y, py, w⟩,
    fun _ _ t q e => .join t (.hop t.ends.2 q e)⟩

theorem Part.toSide {a b : V} (h : Part G (fun x => x ≠ a ∧ x ≠ b) C) :
    Side G a b (fun x => x = a ∨ x = b ∨ C x) := by
  constructor
  · exact .inl rfl
  · exact .inr (.inl rfl)
  · obtain ⟨x, cx⟩ := h.inside
    exact ⟨x, .inr (.inr cx), h.subset cx⟩
  · obtain ⟨y, ⟨ya, yb⟩, ny⟩ := h.outside
    exact ⟨y, fun t => t.elim ya (fun p => p.elim yb ny)⟩
  · intro x y e lx ny
    rcases lx with p | q | cx
    · exact .inl p
    · exact .inr q
    · have py : y ≠ a ∧ y ≠ b :=
        ⟨fun t => ny (.inl t), fun t => ny (.inr (.inl t))⟩
      exact False.elim (ny (.inr (.inr (h.closed cx py e))))

theorem splitConnected (conn : Connected G) :
    ThreeConnected G ∨ ∃ a b L, Side G a b L ∧ (a ≠ b → TwoConnected G) := by
  apply Classical.or_iff_not_imp_left.mpr
  intro fail
  apply Classical.byContradiction
  intro no
  apply fail
  have link : ∀ a b, (a ≠ b → TwoConnected G) → Linked G (fun x => x ≠ a ∧ x ≠ b) := by
    intro a b bi
    apply Classical.byContradiction
    intro cut
    obtain ⟨_, h⟩ := partOfNotLinked cut
    exact no ⟨a, b, _, h.toSide, bi⟩
  have bi : TwoConnected G := by
    refine ⟨conn, ?_⟩
    intro z x y p q
    exact (link z z (fun ne => False.elim (ne rfl)) ⟨p, p⟩ ⟨q, q⟩).weaken
      fun _ t => t.1
  exact ⟨bi, fun a b => link a b (fun _ => bi)⟩

end K33e
