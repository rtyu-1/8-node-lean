import K33e.Recognition.Obstructions

/-!
# Bounded treewidth and input density

We use the chordal completion characterization of width. The later
neighbors of each vertex form a clique and occupy at most w slots.
Unused slots may repeat a vertex. The edge count is proved here.
-/

namespace K33e.Recognition

/-- Planarity in Wagner's forbidden-minor formulation. -/
def Planar (P : Network) : Prop :=
  ¬ Minor (fun x y : Fin 5 => x ≠ y) P.adj ∧ ¬ Minor K33 P.adj

def Narrow (w : ℕ) (G : Network) : Prop :=
  ∃ (order : Fin G.n ≃ Fin G.n) (fill : Graph (Fin G.n))
    (slot : Fin G.n → Fin w → Fin G.n),
    Undirected fill ∧ Loopless fill ∧ (∀ x y, G.adj x y → fill x y) ∧
    (∀ x y z, fill x y → fill x z → order x < order y → order x < order z →
      y ≠ z → fill y z) ∧
    (∀ x y, fill x y → order x < order y → ∃ k, slot x k = y)

theorem Narrow.edge_bound {w : ℕ} {G : Network} (h : Narrow w G) :
    G.m ≤ w * G.n := by
  obtain ⟨order, fill, slot, _, _, incl, _, fits⟩ := h
  have locate : ∀ e, ∃ z : Fin w × Fin G.n, LP.Hop G.ends e z.2 (slot z.2 z.1) := by
    intro e
    let x := (G.ends e).1
    let y := (G.ends e).2
    rcases lt_or_gt_of_ne (order.injective.ne (G.loopless e)) with lt | gt
    · obtain ⟨k, hk⟩ := fits x y (incl x y ⟨e, .inl rfl⟩) lt
      exact ⟨(k, x), Or.inl (by change G.ends e = (x, slot x k); rw [hk])⟩
    · obtain ⟨k, hk⟩ := fits y x (incl y x ⟨e, .inr rfl⟩) gt
      exact ⟨(k, y), Or.inr (by change G.ends e = (slot y k, y); rw [hk])⟩
  choose idx valid using locate
  have inj : Function.Injective idx := by
    intro e f eq
    have a := valid e
    rw [eq] at a
    apply G.simple
    have b := valid f
    unfold LP.Hop at a b ⊢
    rcases b with b | b
    · rw [b]
      exact a
    · rw [b]
      exact a.symm
  simpa using Fintype.card_le_of_injective idx inj

/-- A fixed planar witness and the excluded-planar-minor theorem give
a width cutoff for gain. The cutoff depends on the witness alone. -/
theorem cutoff_of
    (witness : ∃ P, Planar P ∧ P.gain)
    (excluded : ∀ P, Planar P → ∃ w, ∀ G, ¬ below P G → Narrow w G) :
    ∃ w, ∀ G, ¬ Narrow w G → G.gain := by
  obtain ⟨P, plan, gain⟩ := witness
  obtain ⟨w, bound⟩ := excluded P plan
  refine ⟨w, fun G wide => gain_up ?_ gain⟩
  exact Classical.byContradiction fun no => wide (bound G no)

end K33e.Recognition
