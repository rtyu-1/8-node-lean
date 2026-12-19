import K33e.Recognition.Correctness
import K33e.Capacity.Scaling

/-!
# Recognition at every strictly positive assignment of capacities

The program depends only on the topology. The sessions that witness gain
may depend on the capacities. A new session on every edge exactly pays
for the change in the capacity side of the separating inequality.
-/

namespace K33e.Recognition
open Capacity LP Cost
open scoped Classical

def Network.gainAtCapacity (G : Network) (c : Fin G.m → ℝ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (s t : I → Fin G.n) (r : I → ℝ),
    (∀ i, s i ≠ t i) ∧
    SeededAchievable (ids I) (ids (Fin G.m)) G.ends s t r c ∧
    ¬ path_feasible (ids I) (ids (Fin G.m))
      (fun i => routes (ids (Fin G.m)) G.ends (s i) (t i)) usesEdge r c

private theorem residual_gap {I E : Type} [Fintype I] [Fintype E]
    (p b c : E → ℝ) (q r : I → ℝ) {a : ℝ} (pos : 0 < a)
    (gap : bill (ids E) p b < bill (ids I) q r) :
    bill (ids E) p c < bill (ids (I ⊕ E)) (Sum.elim q p)
      (Sum.elim (fun i => a * r i) (fun e => c e - a * b e)) := by
  rw [bill_all, bill_all] at gap ⊢
  rw [Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr]
  have left : ∑ i, q i * (a * r i) = a * ∑ i, q i * r i := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
  have right : ∑ e, p e * (c e - a * b e) =
      (∑ e, p e * c e) - a * ∑ e, p e * b e := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [left, right]
  linarith only [mul_lt_mul_of_pos_left gap pos]

theorem gain_iff_positive (G : Network) (c : Fin G.m → ℝ) (pos : ∀ e, 0 < c e) :
    G.gain ↔ G.gainAtCapacity c := by
  constructor
  · rintro ⟨I, fin, s, t, r, b, dist, _, run, bad⟩
    have code := seeded_iff.mp run
    simp only [one_mul] at bad
    obtain ⟨d, metric, gap⟩ :=
      Lift.metric_gap ⟨ids _, by simp⟩ (Finset.nodup_toList _) code bad
    obtain ⟨a, ha, le⟩ := fit b c pos
    let z e := c e - a * b e
    have aux := direct G.loopless z (fun e => sub_nonneg.mpr (le e))
    have combo := parallel (scale ha code) aux
    rw [show (fun e => a * b e + z e) = c from
      funext fun e => add_sub_cancel _ _] at combo
    refine ⟨I ⊕ Fin G.m, inferInstance, Sum.elim s (fun e => (G.ends e).1),
      Sum.elim t (fun e => (G.ends e).2), Sum.elim (fun i => a * r i) z,
      ?_, seeded_iff.mpr combo, Lift.no_routes (Finset.nodup_toList _) metric ?_⟩
    · rintro (i|e)
      · exact dist i
      · exact G.loopless e
    · have h := residual_gap (fun e => d (G.ends e).1 (G.ends e).2) b c
        (fun i => d (s i) (t i)) r ha gap
      rw [show (fun i => d (Sum.elim s (fun e => (G.ends e).1) i)
        (Sum.elim t (fun e => (G.ends e).2) i)) =
          Sum.elim (fun i => d (s i) (t i)) (fun e => d (G.ends e).1 (G.ends e).2)
        from funext fun i => by cases i <;> rfl]
      exact h
  · rintro ⟨I, fin, s, t, r, dist, run, bad⟩
    exact ⟨I, fin, s, t, r, c, dist, fun e => (pos e).le, run, by
      simpa only [one_mul] using bad⟩

/-- One list, program and constant work simultaneously for all inputs
and all strictly positive capacities. No real numbers are read by the program. -/
def PositiveRecognition : Prop :=
  ∃ (F : List Network) (p : Program) (C : ℕ), Basis F ∧
    (∀ (G : Network) (c : Fin G.m → ℝ), (∀ e, 0 < c e) →
      (G.gainAtCapacity c ↔ ∃ H ∈ F, below H G) ∧
      ∀ x, Valid G x → ∃ b, (p.run x).1 = some b ∧ (b = true ↔ G.gainAtCapacity c)) ∧
    (∀ x, (p.run x).2 ≤ C * (x.n + 1)) ∧
    (∀ x, 0 < x.n → (p.run x).2 ≤ C * x.n)

theorem positive_time_of (recog : LinearRecognition Network.gain) : PositiveRecognition := by
  obtain ⟨F, p, C, basis, detects, decides, time, linear⟩ := recog
  refine ⟨F, p, C, basis, ?_, time, linear⟩
  intro G c pos
  rw [← gain_iff_positive G c pos]
  exact ⟨detects G, decides G⟩

end K33e.Recognition
