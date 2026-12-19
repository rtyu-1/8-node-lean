import K33e.Weights.Augmented

/-!
# Reorienting simultaneous edge tests

Marking either orientation of an edge is enough. The map below uses
even and odd probe tags so two probes installed in opposite directions
remain different, including on a zero-length edge.
-/

namespace K33e.Protection
noncomputable section
open Point Lean.Grind Std Classical

variable {V R : Type} [CommRing R]

def orient (d : V → V → R) (E : Graph V) : Point V R → Point V R
  | old x => old x
  | probe i x y a =>
    if E x y then probe (2*i) x y a else probe (2*i+1) y x (d x y - a)

theorem orient_inj (d : V → V → R) (E : Graph V) {p q : Point V R}
    (eq : orient d E p = orient d E q) : p = q := by
  cases p <;> cases q <;> simp only [orient] at eq
  · exact eq
  · split at eq <;> contradiction
  · split at eq <;> contradiction
  · split at eq <;> split at eq <;> simp only [Point.probe.injEq] at eq
    · simp only [Point.probe.injEq]
      exact ⟨by omega, eq.2⟩
    · omega
    · omega
    · simp only [Point.probe.injEq]
      obtain ⟨tag,rfl,rfl,offset⟩ := eq
      exact ⟨by omega,rfl,rfl,by grind only⟩

theorem old_orient (d : V → V → R) (E : Graph V) (xs : List (Point V R)) (x : V) :
    old x ∈ xs.map (orient d E) ↔ old x ∈ xs := by
  constructor
  · intro h
    obtain ⟨p,hp,h⟩ := List.mem_map.mp h
    have e : p = old x := orient_inj d E h
    exact e ▸ hp
  · exact fun h => List.mem_map_of_mem (f := orient d E) h

theorem orient_sees (d : V → V → R) (E : Graph V) (p : Point V R) (H : V → Prop) :
    sees H (orient d E p) ↔ sees H p := by
  cases p with
  | old => rfl
  | probe =>
    simp only [orient]
    split
    · rfl
    · exact and_comm

variable [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R]
  {d : V → V → R} {E F G : Graph V} {S : V → Prop} {k : R} {r : Rows R V}

private theorem orient_shorter (a b : R) : shorter a b = shorter b a := by
  unfold shorter
  split <;> split <;> grind only

theorem orient_travel (m : Metric d) (E : Graph V) (p : Point V R) (z : V) :
    travel d (orient d E p) z = travel d p z := by
  cases p with
  | old => rfl
  | probe i x y a =>
    simp only [orient]
    split
    · rfl
    · simp only [travel,m.sym y x]
      rw [orient_shorter,show d x y - (d x y - a) = a by grind only]

theorem orient_dist (m : Metric d) (E : Graph V) (p q : Point V R) :
    dist d (orient d E p) (orient d E q) = dist d p q := by
  cases p with
  | old x => exact orient_travel m _ _ _
  | probe i x y a =>
    rw [orient]
    split
    · simp only [dist,orient_travel m]
    · simp only [dist,orient_travel m,m.sym y x]
      rw [orient_shorter,show d x y - (d x y - a) = a by grind only]

omit [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R] in
theorem orient_score (m : Metric d) (E : Graph V) (k : R) (r : Rows R V)
    (xs : List (Point V R)) :
    score d k r (xs.map (orient d E)) = score d k r xs := by
  have hitEq : hit (xs.map (orient d E)) = hit xs := by
    funext H
    apply propext
    constructor
    · rintro ⟨p,hp,h⟩
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
      exact ⟨q,hq,(orient_sees d E q H).mp h⟩
    · rintro ⟨p,hp,h⟩
      exact ⟨_,List.mem_map_of_mem hp,(orient_sees d E p H).mpr h⟩
  unfold score
  rw [hitEq,total_map]
  congr 1
  apply total_congr
  intro p _
  cases p with
  | old => rfl
  | probe i x y a =>
    rw [orient]
    split
    · simp only [change,old_orient]
    · simp only [change,old_orient,m.sym y x]
      rw [show d x y - (d x y - a) = a by grind only]
      grind only

theorem Joint.reorient (j : Joint d S E k r) (m : Metric d)
    (choose : ∀ x y, F x y → E x y ∨ E y x) : Joint d S F k r := by
  refine ⟨j.weights,j.corrections,?_,?_⟩
  · intro x y e
    rcases choose x y e with h|h
    · exact j.tight _ _ h
    · have rel := j.tight _ _ h
      unfold Tight at rel ⊢
      rw [m.sym, mass_congr r (p := fun H => H x ∧ H y)
          (q := fun H => H y ∧ H x) (fun _ => and_comm)]
      exact rel
  intro xs nd ok
  have valid : ∀ p ∈ xs.map (orient d E), Allowed d S E p := by
    intro p hp
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    have a := ok q hq
    cases q with
    | old => exact a
    | probe i x y b =>
      obtain ⟨sx,sy,e,n,l,u⟩ := a
      rw [orient]
      split
      · next h => exact ⟨sx,sy,h,n,l,u⟩
      · next h =>
          have eq := m.sym y x
          exact ⟨sy,sx,(choose x y e).resolve_left h,Ne.symm n,by grind only,by grind only⟩
  have out := j.pays _ (nd.map (orient d E) (fun _ _ ne h => ne (orient_inj d E h))) valid
  unfold Pays at out
  rw [orient_score m] at out
  refine ⟨fun ne => out.1 (by simpa using ne),?_⟩
  intro p hp q hq ne
  rw [← orient_dist m E p q]
  exact out.2 _ (List.mem_map_of_mem hp) _ (List.mem_map_of_mem hq)
    (fun eq => ne (orient_inj d E eq))

theorem Certified.reorient (c : Certified d G E) (m : Metric d)
    (choose : ∀ x y, F x y → E x y ∨ E y x) : Certified d G F := by
  obtain ⟨k,r,j,t⟩ := c
  exact ⟨k,r,j.reorient m choose,t⟩

end
end K33e.Protection
