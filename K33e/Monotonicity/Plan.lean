import K33e.Monotonicity.LiftData

/-!
# From branch sets to a plan for both directions of every edge

Choose one representative per branch set and project the whole set onto
its vertex in the minor. A walk within a branch set has zero projected
length. For an edge of the minor we connect its representatives by two
such walks and one edge between the branch sets. Traversing this walk
backwards charges exactly the same physical edges with the same multiplicities.
-/

noncomputable section
namespace K33e.Lift
open LP
open scoped Classical

variable {E F V U : Type} {fs : List F} {out : F → U × U}
  {x y z : U} {p q : List (F × U)} {r s : F → ℝ}

private theorem splice (left : Trace fs out x y p r) (right : Trace fs out y z q s) :
    Trace fs out x z (p ++ q) (fun a => r a + s a) := by
  induction left with
  | stay => simpa only [List.nil_append, zero_add] using right
  | step hf hop _ ih =>
    simpa only [List.cons_append, add_assoc] using Trace.step hf hop (ih right)

private theorem unit_price (w : F → ℝ) (f : F) (nd : fs.Nodup) (hf : f ∈ fs) :
    bill fs w (unit f) = w f := by
  have aux : ∀ l : List F, l.Nodup →
      bill l w (unit f) = if f ∈ l then w f else 0 := by
    intro l hl
    induction l with
    | nil => simp [bill]
    | cons a l ih =>
      obtain ⟨ha, ht⟩ := List.nodup_cons.mp hl
      rw [bill, ih ht]
      by_cases eq : f = a
      · subst a
        simp [unit, ha]
      · simp [unit, eq]
  rw [aux fs nd, if_pos hf]

private def Segment (fs : List F) (out : F → U × U) (w : F → ℝ)
    (x y : U) (c : ℝ) : Prop :=
  ∃ r : F → ℝ, (∀ a, 0 ≤ r a) ∧ bill fs w r = c ∧
    (∃ p, Trace fs out x y p r) ∧ (∃ q, Trace fs out y x q r)

variable {w : F → ℝ} {c b : ℝ}

private theorem segment_stay (x : U) : Segment fs out w x x 0 := by
  refine ⟨fun _ => 0, fun _ => le_rfl, ?_, ⟨[], .stay _⟩, ⟨[], .stay _⟩⟩
  simp [Cost.bill_eq]

private theorem segment_hop (nd : fs.Nodup) {f : F} (hf : f ∈ fs)
    (hop : Hop out f x y) : Segment fs out w x y (w f) := by
  refine ⟨unit f, ?_, unit_price w f nd hf, ⟨[(f,y)], ?_⟩, ⟨[(f,x)], ?_⟩⟩
  · intro a
    unfold unit
    split <;> simp
  · simpa only [add_zero] using Trace.step hf hop (Trace.stay y)
  · simpa only [add_zero] using Trace.step hf hop.symm (Trace.stay x)

private theorem segment_join (a : Segment fs out w x y c)
    (t : Segment fs out w y z b) : Segment fs out w x z (c + b) := by
  obtain ⟨r, hr, er, ⟨p,hp⟩, ⟨p',hp'⟩⟩ := a
  obtain ⟨s, hs, es, ⟨q,hq⟩, ⟨q',hq'⟩⟩ := t
  refine ⟨fun i => r i + s i, fun i => add_nonneg (hr i) (hs i), ?_,
    ⟨p ++ q, splice hp hq⟩, ⟨q' ++ p', ?_⟩⟩
  · rw [← er, ← es]
    simp only [Cost.bill_eq, mul_add, List.sum_map_add]
  · rw [show (fun i => r i + s i) = (fun i => s i + r i) from funext fun _ => add_comm _ _]
    exact splice hq' hp'

/-- The capacity assignment uses the same traversals for both directions.
The total price of each simulated edge equals the distance of its ends. -/
theorem minor_plan [Nonempty V] {es : List E} {ends : E → V × V} {d : V → V → ℝ}
    (minor : Minor (edgeGraph es ends) (edgeGraph fs out)) (nd : fs.Nodup)
    (m : Protection.Metric d) :
    ∃ (place : V → U) (proj : U → V) (M : E → F → ℝ),
      Function.LeftInverse proj place ∧ Plan es ends fs out place M ∧
      ∀ e ∈ es, bill fs (fun a => d (proj (out a).1) (proj (out a).2)) (M e) =
        d (ends e).1 (ends e).2 := by
  obtain ⟨B, model⟩ := minor
  choose place located using model.inhabited
  let proj (u : U) : V := if h : ∃ i, B i u then Classical.choose h else Classical.choice inferInstance
  have owns (i : V) (u : U) (hu : B i u) : proj u = i := by
    have h : ∃ j, B j u := ⟨i,hu⟩
    unfold proj
    rw [dif_pos h]
    exact model.separate (Classical.choose_spec h) hu
  let price (a : F) := d (proj (out a).1) (proj (out a).2)
  have edge {i j : V} {u v : U} (hu : B i u) (hv : B j v)
      (h : edgeGraph fs out u v) : Segment fs out price u v (d i j) := by
    obtain ⟨f,hf,hop⟩ := h
    have eq : price f = d i j := by
      unfold price
      rcases hop with e | e
      · simp only [e, owns i u hu, owns j v hv]
      · simpa only [e, owns i u hu, owns j v hv] using m.sym j i
    rw [← eq]
    exact segment_hop nd hf hop
  have inside {i : V} {u v : U} (h : Walk (edgeGraph fs out) (B i) u v) :
      Segment fs out price u v 0 := by
    induction h with
    | stay => exact segment_stay _
    | hop hu hv a => simpa only [m.diag] using edge hu hv a
    | join _ _ ih ik => simpa only [add_zero] using segment_join ih ik
  have between {i j : V} (h : edgeGraph es ends i j) :
      Segment fs out price (place i) (place j) (d i j) := by
    obtain ⟨u,v,hu,hv,a⟩ := model.adjacent h
    have first := inside (model.connected (located i) hu)
    have last := inside (model.connected hv (located j))
    simpa only [zero_add, add_zero] using segment_join first (segment_join (edge hu hv a) last)
  have lift_edge : ∀ e, ∃ r : F → ℝ, e ∈ es →
      (∀ a, 0 ≤ r a) ∧ bill fs price r = d (ends e).1 (ends e).2 ∧
      (∀ u v, Hop ends e u v → ∃ p, Trace fs out (place u) (place v) p r) := by
    intro e
    by_cases he : e ∈ es
    · have adj : edgeGraph es ends (ends e).1 (ends e).2 := ⟨e,he,Or.inl rfl⟩
      obtain ⟨r,hr,eq,fwd,bwd⟩ := between adj
      refine ⟨r, fun _ => ⟨hr,eq,?_⟩⟩
      rintro u v (hop | hop)
      · rw [hop] at fwd
        exact fwd
      · rw [hop] at bwd
        exact bwd
    · exact ⟨fun _ => 0, fun h => (he h).elim⟩
  choose M valid using lift_edge
  exact ⟨place, proj, M, fun i => owns i _ (located i),
    ⟨fun e he => (valid e he).1, fun e he => (valid e he).2.2⟩,
    fun e he => (valid e he).2.1⟩

end K33e.Lift
