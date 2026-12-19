import K33e.Protocol.Packets
import K33e.Protocol.Randomized

/-!
# Replaying a randomized block along replacement paths

A map may identify vertices. On a collapsed edge the new receiver may
compute the old symbol without receiving a packet. Consequently the
simulation invariant is functional dependence of every old observation,
rather than literal membership of its label in the new view.
-/
namespace K33e.Protocol
noncomputable section
open K33e.Probability

variable {I A V U Ω : Type} {edge : V → V → Prop} {g : U → U → Prop}
  {d : V → V → ℝ} {w : U → U → ℝ} {f : V → U}
  {W : Views V A} {Y : Views U A} {X : A → Setoid Ω}
  {sessions : List I} {src dst : I → V} {bits err : I → ℝ} {es : List (Send V A ℝ)}

/-- A conclusion about every finite block, independent of its alphabet,
public randomness and number of sessions. -/
def PriceBound (edge : V → V → Prop) (d : V → V → ℝ) : Prop :=
  ∀ {I A : Type} {sessions : List I} {src dst : I → V} {bits err : I → ℝ}
    {es : List (Send V A ℝ)}, Randomized edge sessions src dst bits err es →
    (sessions.map (fun i => d (src i) (dst i) * ((1 - err i) * bits i - 1))).sum ≤
      (es.map (charge d)).sum

theorem PriceBound.add {d' : V → V → ℝ} (h : PriceBound edge d) (h' : PriceBound edge d') :
    PriceBound edge (fun x y => d x y + d' x y) := by
  intro I A sessions src dst bits err es run
  unfold charge
  simp only [add_mul, List.sum_map_add]
  exact add_le_add (h run) (h' run)

/-- The list records the successive receivers. Empty paths are allowed. -/
inductive Relay (g : U → U → Prop) (w : U → U → ℝ) : U → U → List U → ℝ → Prop where
  | stay (x) : Relay g w x x [] 0
  | step {x y z path c} : g x y → Relay g w y z path c →
      Relay g w x z (y :: path) (w x y + c)

theorem Relay.direct {x y : U} (w : U → U → ℝ) (e : g x y) :
    Relay g w x y [y] (w x y) := by
  simpa using Relay.step e (Relay.stay (w := w) y)

def hops (label : A) (cost : ℝ) : U → List U → List (Send U A ℝ)
  | _, [] => []
  | x, y :: path => ⟨x, y, label, cost⟩ :: hops label cost y path

def replay (f : V → U) (route : V → V → List U) (es : List (Send V A ℝ)) :=
  es.flatMap fun e => hops e.label e.cost (f e.sender) (route e.sender e.receiver)

def Simulates (X : A → Setoid Ω) (f : V → U) (W : Views V A) (Y : Views U A) :=
  ∀ z a, W z a → Knows X Y (f z) a

theorem simulates_start (X : A → Setoid Ω) (f : V → U) (raw : A → Prop) (source : A → V) :
    Simulates X f (start raw source) (start raw (f ∘ source)) := by
  rintro z a ⟨ha, rfl⟩
  exact knows_of_mem X ⟨ha, rfl⟩

theorem Simulates.after (sim : Simulates X f W Y) (e : Send V A ℝ)
    (ms : List (Send U A ℝ)) (delivered : Knows X (finish Y ms) (f e.receiver) e.label) :
    Simulates X f (receive W e) (finish Y ms) := by
  rintro z a (h | ⟨rfl, rfl⟩)
  · exact (sim _ _ h).finish _
  · exact delivered

theorem Relay.forward {x y : U} {path : List U} {c : ℝ} {a : A} {n : ℕ}
    (p : Relay g w x y path c) (hn : 0 < n) (msg : Ω → Fin n) (hm : X a = Setoid.ker msg)
    (ready : Knows X Y x a) :
    let ms := hops a (Real.log n / Real.log 2) x path
    Scheduled X g Y ms ∧ Knows X (finish Y ms) y a ∧
      (ms.map (charge w)).sum = c * (Real.log n / Real.log 2) := by
  induction p generalizing Y with
  | stay => exact ⟨True.intro, ready, by simp [hops]⟩
  | @step x t y path c e _ ih =>
    let m : Send U A ℝ := ⟨x, t, a, Real.log n / Real.log 2⟩
    have encode : Encoded X g Y m := by
      have ok : ∀ s t, (view X (Y x)).r s t → msg s = msg t := by
        intro s t h
        have r := ready _ _ h
        rw [hm] at r
        exact r
      exact ⟨e, n, hn, rfl, Quotient.lift (s := view X (Y x)) msg ok, hm⟩
    have known : Knows X (receive Y m) t a := knows_of_mem X (.inr ⟨rfl, rfl⟩)
    obtain ⟨sched, done, fee⟩ := ih known
    refine ⟨⟨encode, sched⟩, done, ?_⟩
    simp only [hops, List.map_cons, List.sum_cons, fee, add_mul]
    rfl

variable {route : V → V → List U}

theorem Scheduled.replay (run : Scheduled X edge W es) (sim : Simulates X f W Y)
    (paths : ∀ x y, edge x y → Relay g w (f x) (f y) (route x y) (d x y)) :
    Scheduled X g Y (replay f route es) ∧
    Simulates X f (finish W es) (finish Y (replay f route es)) ∧
    ((replay f route es).map (charge w)).sum = (es.map (charge d)).sum := by
  induction es generalizing W Y with
  | nil => exact ⟨True.intro, sim, rfl⟩
  | cons e es ih =>
    obtain ⟨⟨he, n, hn, hc, encode, heq⟩, tail⟩ := run
    let msg (a : Ω) := encode (Quotient.mk _ a)
    have ready : Knows X Y (f e.sender) e.label := by
      intro a b hab
      rw [heq]
      exact congrArg encode (Quotient.sound (fun t ht => sim _ _ ht _ _ hab))
    let ms := hops e.label e.cost (f e.sender) (route e.sender e.receiver)
    have head : Scheduled X g Y ms ∧ Knows X (finish Y ms) (f e.receiver) e.label ∧
        (ms.map (charge w)).sum = charge d e := by
      unfold ms charge
      rw [hc]
      exact (paths _ _ he).forward hn msg heq ready
    obtain ⟨sched, delivered, fee⟩ := head
    obtain ⟨sched', final, fees⟩ := ih tail (sim.after e ms delivered)
    have eq : Protocol.replay f route (e :: es) = ms ++ Protocol.replay f route es := rfl
    rw [eq, finish_append, List.map_append, List.sum_append, fee, fees,
      List.map_cons, List.sum_cons]
    exact ⟨sched.append sched', final, rfl⟩

theorem Simulates.decoded [Fintype Ω] {D : Law Ω} {z : V} {a : A} {b ε : ℝ}
    (sim : Simulates X f W Y) (dec : Decoded D X a (W z) b ε) :
    Decoded D X a (Y (f z)) b ε := by
  obtain ⟨n, hn, hc, hu, msg, he, decode, h⟩ := dec
  have restr : ∀ a b, (view X (Y (f z))).r a b → (view X (W z)).r a b :=
    fun a b hab t ht => sim _ _ ht a b hab
  exact ⟨n, hn, hc, hu, msg, he,
    Quotient.lift (s := view X (Y (f z))) (fun a => decode (Quotient.mk _ a))
      (fun a b hab => congrArg decode (Quotient.sound (restr a b hab))), h⟩

theorem Realized.replay (run : Realized edge sessions src dst bits err es)
    (paths : ∀ x y, edge x y → Relay g w (f x) (f y) (route x y) (d x y)) :
    Realized g sessions (f ∘ src) (f ∘ dst) bits err (replay f route es) ∧
    ((replay f route es).map (charge w)).sum = (es.map (charge d)).sum := by
  obtain ⟨Ω, fΩ, D, X, label, seeds, source, sink, nd, prod, schedule, dec⟩ := run
  obtain ⟨h, sim, fee⟩ := schedule.replay (simulates_start X f _ _) paths
  refine ⟨⟨Ω, fΩ, D, X, label, seeds, f ∘ source, f ∘ sink, nd, prod, h, ?_⟩, fee⟩
  intro i hi
  obtain ⟨hs, ht, decoded⟩ := dec i hi
  exact ⟨congrArg f hs, congrArg f ht, sim.decoded decoded⟩

theorem Randomized.replay (run : Randomized edge sessions src dst bits err es)
    (paths : ∀ x y, edge x y → Relay g w (f x) (f y) (route x y) (d x y)) :
    Randomized g sessions (f ∘ src) (f ∘ dst) bits err (replay f route es) ∧
    ((replay f route es).map (charge w)).sum = (es.map (charge d)).sum := by
  obtain ⟨C, fC, D, errors, branches, avg⟩ := run
  refine ⟨⟨C, fC, D, errors, fun c => ((branches c).replay paths).1, avg⟩, ?_⟩
  rw [← D.expect_const ((Protocol.replay f route es).map (charge w)).sum, ← D.expect_const (es.map (charge d)).sum]
  exact D.expect_congr fun c => ((branches c).replay paths).2

/-- Pull back any bound via a vertex map admitting length-preserving
relay paths. The chosen route depends only on the original ordered edge. -/
theorem PriceBound.pull (h : PriceBound g w) (f : V → U)
    (paths : ∀ x y, edge x y → ∃ path, Relay g w (f x) (f y) path (w (f x) (f y))) :
    PriceBound edge (fun x y => w (f x) (f y)) := by
  classical
  have all : ∀ x y, ∃ path, edge x y → Relay g w (f x) (f y) path (w (f x) (f y)) := by
    intro x y
    by_cases he : edge x y
    · obtain ⟨p, hp⟩ := paths _ _ he
      exact ⟨p, fun _ => hp⟩
    · exact ⟨[], fun e => False.elim (he e)⟩
  choose path valid using all
  intro I A sessions src dst bits err es run
  obtain ⟨sim, eq⟩ := run.replay (d := fun x y => w (f x) (f y)) valid
  rw [← eq]
  exact h sim

end
end K33e.Protocol
