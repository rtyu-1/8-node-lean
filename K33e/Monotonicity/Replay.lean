import K33e.Monotonicity.LiftData

/-!
# Replaying a block on the graph containing a minor

The host schedule is chosen from the original schedule before any random
seed is fixed. A transmission uses its original alphabet on each hop.
The host load on edge a is the sum over minor edges e of the original
load on e times the number of traversals M e a.
-/

noncomputable section

namespace K33e.Lift
open LP Protocol Cost
open scoped Classical

variable {E F V U I A : Type} {es : List E} {ends : E → V × V}
    {fs : List F} {out : F → U × U} {place : V → U} {M : E → F → ℝ}
    {sessions : List I} {src dst : I → V} {bits err : I → ℝ} {used : E → ℝ}

private def packets (a : A) (c : ℝ) : U → List (F × U) → List (Event F U A)
  | _, [] => []
  | x, (f,y) :: p => (f, ⟨x,y,a,c⟩) :: packets a c y p

private theorem packet_spec {x z : U} {p : List (F × U)} {m : F → ℝ}
    (path : Trace fs out x z p m) (a : A) (c : ℝ) (hc : 0 ≤ c) :
    (∀ t ∈ packets a c x p, Legal fs out t) ∧
    (∀ f, load (packets a c x p) f = m f * c) ∧
    (packets a c x p).map Prod.snd = hops a c x (p.map Prod.snd) ∧
    Relay (edgeGraph fs out) (fun _ _ => 0) x z (p.map Prod.snd) 0 := by
  induction path with
  | stay x =>
    exact ⟨by simp [packets], by simp [packets, load], rfl, .stay x⟩
  | @step x y z f p m hf hop _ ih =>
    obtain ⟨legal, loads, sends, route⟩ := ih
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro t ht
      rcases List.mem_cons.mp ht with rfl | h
      · exact ⟨hf, hop, hc⟩
      · exact legal _ h
    · intro b
      rw [packets]
      change (if f = b then c else 0) + load (packets a c y p) b = _
      rw [loads, add_mul]
      by_cases h : f = b <;> simp [unit, h]
    · simp only [packets, List.map_cons, sends, hops]
    · simpa only [List.map_cons, zero_add] using Relay.step ⟨f,hf,hop⟩ route

/-- In every realization the chosen host schedule simulates the given
one, even if some of the old labels are now known by computation alone. -/
private def Preserves (es : List E) (ends : E → V × V)
    (fs : List F) (out : F → U × U) (place : V → U)
    (old : List (Event E V A)) (new : List (Event F U A)) : Prop :=
  ∀ {Ω : Type} {X : A → Setoid Ω} {W : Views V A} {Y : Views U A},
    Scheduled X (edgeGraph es ends) W (old.map Prod.snd) →
    Simulates X place W Y →
    Scheduled X (edgeGraph fs out) Y (new.map Prod.snd) ∧
    Simulates X place (finish W (old.map Prod.snd)) (finish Y (new.map Prod.snd))

private theorem expand_schedule (plan : Plan es ends fs out place M)
    (old : List (Event E V A)) (ok : ∀ t ∈ old, Legal es ends t) :
    ∃ new : List (Event F U A), (∀ t ∈ new, Legal fs out t) ∧
      (∀ f, load new f = (old.map fun t => M t.1 f * t.2.cost).sum) ∧
      Preserves es ends fs out place old new := by
  induction old with
  | nil =>
    refine ⟨[], by simp, by simp [load], ?_⟩
    intro Ω X W Y _ sim
    exact ⟨True.intro, sim⟩
  | cons t ts ih =>
    obtain ⟨he, hop, hc⟩ := ok t List.mem_cons_self
    obtain ⟨p, path⟩ := plan.route t.1 he _ _ hop
    obtain ⟨legal, loads, sends, route⟩ := packet_spec path t.2.label t.2.cost hc
    obtain ⟨tail, valid, total, preserve⟩ :=
      ih (fun s hs => ok s (List.mem_cons_of_mem _ hs))
    let head := packets t.2.label t.2.cost (place t.2.sender) p
    refine ⟨head ++ tail, ?_, ?_, ?_⟩
    · intro s hs
      exact (List.mem_append.mp hs).elim (legal s) (valid s)
    · intro f
      have split : load (head ++ tail) f = load head f + load tail f := by
        simp only [load, List.map_append, List.sum_append]
      rw [split, total, List.map_cons, List.sum_cons]
      exact congrArg (· + _) (loads f)
    · intro Ω X W Y run sim
      obtain ⟨⟨_, n, hn, eq, enc, ker⟩, rest⟩ := run
      let msg (a : Ω) := enc (Quotient.mk _ a)
      have ready : Knows X Y (place t.2.sender) t.2.label := by
        intro a b hab
        rw [ker]
        exact congrArg enc (Quotient.sound (fun i hi => sim _ _ hi _ _ hab))
      have first : Scheduled X (edgeGraph fs out) Y (head.map Prod.snd) ∧
          Knows X (finish Y (head.map Prod.snd)) (place t.2.receiver) t.2.label := by
        unfold head
        rw [sends, eq]
        have fwd := route.forward hn msg ker ready
        exact ⟨fwd.1, fwd.2.1⟩
      obtain ⟨sched, final⟩ := preserve rest (sim.after t.2 _ first.2)
      rw [List.map_append, finish_append]
      exact ⟨first.1.append sched, final⟩

private theorem transfer_realized {old : List (Event E V A)} {new : List (Event F U A)}
    (preserve : Preserves es ends fs out place old new)
    (run : Realized (edgeGraph es ends) sessions src dst bits err (old.map Prod.snd)) :
    Realized (edgeGraph fs out) sessions (place ∘ src) (place ∘ dst) bits err
      (new.map Prod.snd) := by
  obtain ⟨Ω, fin, D, X, label, seeds, source, sink, nd, prod, schedule, dec⟩ := run
  obtain ⟨sched, sim⟩ := preserve schedule (simulates_start X place _ _)
  refine ⟨Ω, fin, D, X, label, seeds, place ∘ source, place ∘ sink, nd, prod, sched, ?_⟩
  intro i hi
  obtain ⟨hs, ht, decoded⟩ := dec i hi
  exact ⟨congrArg place hs, congrArg place ht, sim.decoded decoded⟩

/-- A minor block lifts to a host block with identical message sizes and
error bounds. Both orientations share the capacity of each physical edge. -/
theorem Plan.block (plan : Plan es ends fs out place M) (nd : es.Nodup)
    (run : Cost.Block sessions es ends src dst bits err used) :
    Cost.Block sessions fs out (place ∘ src) (place ∘ dst) bits err
      (capacities es M used) := by
  obtain ⟨A, old, legal, randomized, within⟩ := run
  obtain ⟨new, valid, loads, preserve⟩ := expand_schedule plan old legal
  obtain ⟨C, fin, D, errors, branches, avg⟩ := randomized
  refine ⟨A, new, valid, ⟨C, fin, D, errors, fun c =>
    transfer_realized preserve (branches c), avg⟩, ?_⟩
  intro f _
  rw [loads, ← bill_load nd (fun e => M e f) old (fun t ht => (legal t ht).1)]
  exact bill_le es _ _ _ (fun e he => plan.nonneg e he f) within

end K33e.Lift
