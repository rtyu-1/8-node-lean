import K33e.Graph.WheelOrder
import K33e.Graph.SplitK4
import K33e.Graph.SmallSplit

/-! The base of contraction induction and all non-wheel split cases. -/

namespace K33e

universe u v
variable {V : Type u} {G : Graph V}

/-- On four distinct vertices, deleting the other two forces any pair
to be adjacent. If an enumeration repeats, three places suffice. -/
theorem classifySmall (small : AtMost V 4) (sym : Undirected G)
    (loop : Loopless G) (tri : ThreeConnected G) : Classified G := by
  by_cases few : AtMost V 3
  · exact .inl few
  obtain ⟨xs, len, all⟩ := small
  have eq : xs.length = 4 := by
    have n : ¬ xs.length ≤ 3 := fun h => few ⟨xs, h, all⟩
    omega
  let f (i : Fin 4) := xs.get (Fin.cast eq.symm i)
  have onto : ∀ x, ∃ i, f i = x := by
    intro x
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp (all x)
    exact ⟨Fin.cast eq i, rfl⟩
  have others : ∀ i j : Fin 4, i ≠ j →
      ∃ p q, i ≠ p ∧ i ≠ q ∧ j ≠ p ∧ j ≠ q ∧
        ∀ x, x = i ∨ x = j ∨ x = p ∨ x = q := by decide
  have inj : ∀ ⦃i j⦄, f i = f j → i = j := by
    intro i j e
    apply Classical.byContradiction
    intro ne
    obtain ⟨p, q, _, _, _, _, cover⟩ := others i j ne
    apply few
    refine ⟨[f j, f p, f q], Nat.le_refl _, ?_⟩
    intro x
    obtain ⟨k, rfl⟩ := onto x
    rcases cover k with rfl | rfl | rfl | rfl <;> simp_all only [List.mem_cons,
      List.not_mem_nil, or_false, or_true, true_or]
  refine .inr (.inl ⟨f, inj, onto, ?_⟩)
  intro i j
  constructor
  · intro ne
    obtain ⟨p, q, ip, iq, jp, jq, cover⟩ := others i j ne
    apply Classical.byContradiction
    intro no
    apply Part.notLinked (C := fun x => x = f j) _ (tri.2 (f p) (f q))
    refine ⟨?_, ⟨f j, rfl⟩, ⟨f i, ⟨fun h => ip (inj h), fun h => iq (inj h)⟩,
      fun h => ne (inj h)⟩, ?_⟩
    · rintro _ rfl
      exact ⟨fun h => jp (inj h), fun h => jq (inj h)⟩
    · rintro _ x rfl hx edge
      obtain ⟨k, rfl⟩ := onto x
      rcases cover k with rfl | rfl | rfl | rfl
      · exact False.elim (no (sym edge))
      · rfl
      · exact False.elim (hx.1 rfl)
      · exact False.elim (hx.2 rfl)
  · rintro e rfl
    exact loop _ e

theorem VertexIso.wheel4 {f : Fin 5 → V} (iso : VertexIso Wheel4 G f) : IsWheel G := by
  let r (i : Nat) := if h : i < 4 then f ⟨i, by omega⟩ else f 4
  have atRim (i : Nat) (hi : i < 4) : r i = f ⟨i, by omega⟩ := by simp [r, hi]
  refine ⟨f 4, 4, r, Nat.le_refl _, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    rw [atRim i hi]
    intro e
    have bad : i = 4 := congrArg Fin.val (iso.injective e)
    omega
  · intro i j hi hj e
    rw [atRim i hi, atRim j hj] at e
    exact congrArg Fin.val (iso.injective e)
  · intro x
    obtain ⟨i, rfl⟩ := iso.surjective x
    by_cases hi : i.val < 4
    · exact .inr ⟨i.val, hi, atRim i.val hi⟩
    · exact .inl (congrArg f (by omega))
  · intro i hi
    rw [atRim i hi, ← iso.edge]
    refine ⟨?_, .inl rfl⟩
    intro e
    have bad : 4 = i := congrArg Fin.val e
    omega
  · intro i j hi hj
    rw [atRim i hi, atRim j hj, ← iso.edge]
    simp only [Wheel4, ne_eq, Fin.ext_iff, RimEdge, show (4 : Fin 5).val = 4 from rfl]
    omega

theorem Split.classifyNonWheel {U : Type v} {H : Graph U} {i : U} {f : U → V} {b : V}
    (s : Split H G i f b) (classH : Classified H) (nonwheel : ¬ IsWheel H)
    (large : ¬ AtMost V 4) (sym : Undirected G) (loop : Loopless G) (free : JFree G) :
    Classified G := by
  rcases classH with ⟨xs, len, all⟩ | ⟨g, iso⟩ | ⟨g, iso⟩ | ⟨g, iso⟩ | ⟨g, iso⟩ | wh
  · exfalso
    apply large
    refine ⟨b :: xs.map f, by simp; omega, ?_⟩
    intro x
    rcases s.cover x with h | ⟨y, rfl⟩
    · exact List.mem_cons.mpr (.inl h)
    · exact List.mem_cons.mpr (.inr (List.mem_map.mpr ⟨y, all y, rfl⟩))
  · obtain ⟨_, _, t⟩ := s.reindex iso
    rcases t.k4 sym loop with ⟨_, h⟩ | k5e | k5
    · exact .inr (.inr (.inr (.inr (.inr h.wheel4))))
    · exact .inr (.inr (.inr (.inl k5e)))
    · exact .inr (.inr (.inl k5))
  · obtain ⟨_, _, t⟩ := s.reindex iso
    exact False.elim (free (t.k5 sym))
  · obtain ⟨_, _, t⟩ := s.reindex iso
    exact False.elim (free (t.k5e sym))
  · obtain ⟨_, _, t⟩ := s.reindex iso
    exact False.elim (free (t.prism sym))
  · exact False.elim (nonwheel wh)

end K33e
