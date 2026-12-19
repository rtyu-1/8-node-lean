import K33e.Wheel.WheelRefine
import K33e.Wheel.K23Layout
import K33e.Weights.Augmented

/-!
# From an exact decomposition to a single wheel certificate

Refine every summand, preserving all distances. This gives a common
orientation in which all probe tests add and all spokes stay tight.
-/

namespace K33e.Wheel
noncomputable section

open K33e.Protection
variable {V : Type} {G : Graph V} {h : V} {k : Nat} {r : Nat → V}
  {D : V → V → ℝ}

namespace Refinement

private theorem place_one (w : WheelOrder G h k r) (t : Term V ℝ) (pure : PureTerm h t)
    (geo : Intrinsic (distance ℝ t.kind t.label) G) :
    ∃ us : List (Term V ℝ), (∀ z ∈ us, Placed h k r z) ∧
    ∀ x y, sumDist us x y = t.cost * distance ℝ t.kind t.label x y := by
  obtain ⟨c, a, φ⟩ := t
  change Intrinsic (distance ℝ a φ) G at geo
  change ∃ us, (∀ z ∈ us, Placed h k r z) ∧
    ∀ x y, sumDist us x y = c * distance ℝ a φ x y
  obtain ⟨pos, form⟩ := pure
  dsimp only at form
  rcases form with ⟨rfl, hub, lab⟩ | ⟨rfl, hub, lab⟩
  · refine ⟨[⟨c, .cut, φ⟩], ?_, by simp [sumDist, blend]⟩
    exact List.forall_mem_singleton.mpr (cut pos hub lab)
  · by_cases full : ∀ n ∈ [0,2,4,5], ∃ x, φ x = n
    · obtain ⟨ψ, eq, layout, center, rim⟩ := k23_layout w φ hub lab full geo
      refine ⟨[⟨c, .k23, ψ⟩], ?_, by simp [sumDist, blend, eq]⟩
      refine List.forall_mem_singleton.mpr ⟨pos, layout, ?_⟩
      intro x nx
      have := rim x nx
      change (ψ x, ψ h) ∈ spoke .k23
      simp [spoke, center]
      omega
    · exact incomplete hub lab full pos

theorem place_all (w : WheelOrder G h k r) (ts : List (Term V ℝ))
    (pure : ∀ t ∈ ts, PureTerm h t) (geo : Intrinsic (sumDist ts) G) :
    ∃ us : List (Term V ℝ), (∀ z ∈ us, Placed h k r z) ∧ sumDist us = sumDist ts := by
  have parts := intrinsic_terms (fun z hz => pure_positive (pure z hz)) geo
  clear geo
  induction ts with
  | nil => exact ⟨[], by simp⟩
  | cons t ts ih =>
    obtain ⟨pt, ps⟩ := List.forall_mem_cons.mp pure
    obtain ⟨gt, gs⟩ := List.forall_mem_cons.mp parts
    obtain ⟨us, good, edge⟩ := place_one w t pt gt
    obtain ⟨vs, rest, eq⟩ := ih ps gs
    refine ⟨us ++ vs, ?_, ?_⟩
    · intro z hz
      exact (List.mem_append.mp hz).elim (good z) (rest z)
    · funext x y
      rw [Theta.sum_append, edge, eq]
      rfl

theorem rim_direction (w : WheelOrder G h k r) {x y : V} (nx : x ≠ h) (ny : y ≠ h)
    (e : G x y) : clockwise r k x y ∨ clockwise r k y x := by
  obtain ⟨i,hi,rfl⟩ := (w.cover x).resolve_left nx
  obtain ⟨j,hj,rfl⟩ := (w.cover y).resolve_left ny
  have next (n : Nat) (lt : n < k) : (n+1)%k = if n+1 = k then 0 else n+1 := by
    split
    · next h => rw [h, Nat.mod_self]
    · exact Nat.mod_eq_of_lt (by omega)
  have a := next i hi
  have b := next j hj
  rcases (w.rim hi hj).mp e with eq | eq | eq | eq
  · exact .inl ⟨i,hi,rfl,congrArg r (by rw [a]; split <;> omega)⟩
  · exact .inr ⟨j,hj,rfl,congrArg r (by rw [b]; split <;> omega)⟩
  · exact .inr ⟨j,hj,rfl,congrArg r (by rw [b]; split <;> omega)⟩
  · exact .inl ⟨i,hi,rfl,congrArg r (by rw [a]; split <;> omega)⟩

end Refinement

open Refinement

/-- Every labelled rim edge is protected simultaneously. All physical
edges, in either orientation, attain their exact lengths. -/
theorem certify_pure (w : WheelOrder G h k r) (sym : Undirected G) (loop : Loopless G)
    (geo : Intrinsic D G) (ts : List (Term V ℝ))
    (pure : ∀ z ∈ ts, PureTerm h z) (eq : D = sumDist ts) :
    Certified D G (clockwise r k) := by
  obtain ⟨us, placed, same⟩ := place_all w ts pure (eq ▸ geo)
  have identical := eq.trans same.symm
  rw [identical] at geo ⊢
  have pos : ∀ z ∈ us, Positive z :=
    fun z hz => ⟨(placed z hz).1, row_metric (placed z hz).2.1⟩
  have parts := intrinsic_terms pos geo
  have ready : ∀ z ∈ us, Admissible (fun _ => True) (clockwise r k) z := by
    intro z hz
    exact ⟨(pos z hz).1.le, (placed z hz).2.1,
      intrinsic_aligned w sym (pos z hz).2 (parts z hz)⟩
  have j := sum_joint ready rfl
  refine ⟨_, _, j, ?_⟩
  have flip (x y) (tight : Tight (sumDist us) (sumK us) (sumRows us) y x) :
      Tight (sumDist us) (sumK us) (sumRows us) x y := by
    unfold Tight at *
    rw [(total_metric pos).sym x y]
    simpa only [and_comm] using tight
  have spoke_tight (x) (nx : x ≠ h) :
      Tight (sumDist us) (sumK us) (sumRows us) x h := by
    apply sum_tight
    intro z hz
    exact List.mem_append.mpr (.inr ((placed z hz).2.2 x nx))
  intro x y e _
  by_cases hx : x = h
  · subst x
    exact flip _ _ (spoke_tight y (fun eq => loop h (eq ▸ e)))
  by_cases hy : y = h
  · subst y
    exact spoke_tight x hx
  rcases rim_direction w hx hy e with cw | ccw
  · exact j.tight x y cw
  · exact flip _ _ (j.tight y x ccw)

end
end K33e.Wheel
