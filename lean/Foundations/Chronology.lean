import Foundations.Cost
import Foundations.CutReceipt

-- Omit unused constructor equality lemmas that require propositional extensionality.
set_option genInjectivity false

/-!
# Chronological source of the directional accounting identities

A selected tape interleaves the per-direction symbol lists. We prove
the chain identity of Data.Entropy by induction on this interleaving.
A sender component sees its earlier boundary and owns its local inputs.
The complementary side replays its messages outside the component.
The induced conditional-entropy identity, monotonicity of the observation
masks, and zero charge when no local input remains unknown are conclusions.
-/
namespace NCC41.Paper.Constructive.Data

open Lean.Grind Std Bound NCC41.ZeroRecovery
open AddCommMonoid AddCommGroup

private def Has (u v : Mask) : Prop := join u v = u

private theorem own (u : Mask) : Has u u := join_self u
private theorem fstH (u v : Mask) : Has (join u v) u := by
  unfold Has
  rw [join_swap,join_self]
private theorem sndH (u v : Mask) : Has (join u v) v := by
  unfold Has
  rw [join_assoc,join_self]
private theorem Has.trans {u v w : Mask} (h : Has u v) (g : Has v w) : Has u w := by
  unfold Has at *
  calc
    join u w = join (join u v) w := congrArg (fun x => join x w) h.symm
    _ = u := by rw [join_assoc,g,h]
private theorem Has.both {u v w : Mask} (h : Has u v) (g : Has u w) :
    Has u (join v w) := by
  unfold Has at *
  rw [← join_assoc,h,g]

def collect (f : Nat → Mask) (keep : Bits) : List Nat → Mask
  | [] => []
  | i :: l => join (if keep i then f i else []) (collect f keep l)

private theorem projectMasks {f : Nat → Mask} {k l : Bits}
    (sub : ∀ i, k i = true → l i = true) (xs : List Nat) :
    Has (collect f l xs) (collect f k xs) := by
  induction xs with
  | nil => exact own _
  | cons i xs ih =>
    rw [collect,collect]
    apply Has.both _ ((sndH _ _).trans ih)
    cases h : k i with
    | false => exact join_zero _
    | true =>
      rw [if_pos (sub i h)]
      exact fstH _ _

variable {M : Type} [CommRing M] {p : Data M}

omit [CommRing M] in
private theorem hasInputs {K : Bits} {u : Mask} {xs : List Nat}
    (each : ∀ i ∈ xs, K i = true → Has u (p.value i)) :
    Has u (p.given K xs) := by
  induction xs with
  | nil => exact join_zero _
  | cons i xs ih =>
    rw [given]
    apply Has.both _ (ih (fun j hj => each j (List.mem_cons_of_mem _ hj)))
    cases h : K i with
    | false => exact join_zero _
    | true => exact each i List.mem_cons_self h

/-- Each step inserts one new event in its direction's list in reverse
order. The masks before each such step are the actual selected prefixes. -/
inductive Weave (p : Data M) (before : Nat → List Nat → Mask) (F : List Nat) :
    (Nat → List Nat) → Mask → Prop where
  | start (r : Nat → List Nat) (empty : ∀ d ∈ F, r d = []) : Weave p before F r []
  | send {r s : Nat → List Nat} {v : Mask} {d t : Nat}
      (prev : Weave p before F r v) (hd : d ∈ F) (ht : t ∈ p.symbol d)
      (whenSent : before t F = v) (add : s d = t :: r d)
      (rest : ∀ e, e ≠ d → s e = r e) :
      Weave p before F s (join v (p.payload t))

/-- The Boolean masks are structural encodings of which inputs and
past symbols fall in the sender component. Tags associate an earlier
transmission to a point of the subdivided communication graph. -/
structure Masks (p : Data M) where
  before : Nat → List Nat → Mask
  earlier : Nat → List Nat
  tag : Nat → Nat
  remote : Nat → List Nat → Bits
  inside : Nat → List Nat → Bits
  visible : Nat → List Nat → Bits → Bits
  remote_iff : ∀ d F t, remote d F t = true ↔ ¬ p.comp d F (tag t)
  inside_iff : ∀ d F i, inside d F i = true ↔ p.comp d F (p.src i)
  unknown_iff : ∀ d F K i, p.unknown d F K i ↔ p.comp d F (p.src i) ∧ K i ≠ true
  visible_iff : ∀ d F K i, visible d F K i = true ↔ ¬p.unknown d F K i
  shape : ∀ d t F K, p.obs d t F K =
    join (collect p.payload (remote d F) (earlier t)) (p.given (visible d F K) p.ids)
  interleaved : ∀ F : List Nat, Weave p before F p.symbol (p.tape F)

namespace Masks
variable (m : Masks p)

def outside (d : Nat) (F : List Nat) : Bits := fun i => !(m.inside d F i)

def a (d : Nat) (F : List Nat) := p.given (m.inside d F) p.ids
def b (d : Nat) (F : List Nat) := p.given (m.outside d F) p.ids
def traces (d t : Nat) (F : List Nat) :=
  collect p.payload (m.remote d F) (m.earlier t)

include m in
omit [CommRing M] in
theorem refineObs (d : Nat) (F G : List Nat) (K L : Bits)
    (smaller : ∀ v, p.comp d F v → p.comp d G v)
    (unknown : ∀ i, p.unknown d F K i → p.unknown d G L i)
    (t : Nat) : ∃ more, join (p.obs d t G L) more = p.obs d t F K := by
  refine ⟨p.obs d t F K,?_⟩
  rw [join_comm,m.shape,m.shape]
  apply Has.both
  · apply Has.trans (fstH _ _)
    apply projectMasks
    intro e he
    exact (m.remote_iff _ _ _).mpr (fun h => (m.remote_iff _ _ _).mp he (smaller _ h))
  · apply Has.trans (sndH _ _)
    apply hasInputs
    intro i hi hv
    exact p.known _ _ hi ((m.visible_iff _ _ _ _).mpr
      (fun h => (m.visible_iff _ _ _ _).mp hv (unknown i h)))

omit [CommRing M] in
private theorem party (d : Nat) (F : List Nat) {i : Nat} (hi : i ∈ p.ids) :
    Has (m.a d F) (p.value i) ∨ Has (m.b d F) (p.value i) := by
  cases h : m.inside d F i with
  | true => exact Or.inl (p.known _ _ hi h)
  | false =>
    apply Or.inr
    have out : m.outside d F i = true := by rw [outside,h]; rfl
    exact p.known _ _ hi out

omit [CommRing M] in
private theorem visibleInputs (d : Nat) (F : List Nat) (K : Bits) :
    Has (join (p.given K p.ids) (m.b d F)) (p.given (m.visible d F K) p.ids) := by
  apply hasInputs
  intro i hi hv
  cases hk : K i with
  | true => exact (fstH _ _).trans (p.known _ _ hi hk)
  | false =>
    cases h : m.inside d F i with
    | false =>
      have out : m.outside d F i = true := by rw [outside,h]; rfl
      exact (sndH _ _).trans (p.known _ _ hi out)
    | true =>
      have no := (m.visible_iff _ _ _ _).mp hv
      have n : K i ≠ true := fun yes => Bool.noConfusion (hk.symm.trans yes)
      exact False.elim (no ((m.unknown_iff _ _ _ _).mpr ⟨(m.inside_iff _ _ _).mp h,n⟩))

omit [CommRing M] in
private theorem supplied (d : Nat) (F : List Nat) (K : Bits) :
    Has (p.given (m.visible d F K) p.ids) (p.given K p.ids) := by
  apply hasInputs
  intro i hi hk
  exact p.known _ _ hi ((m.visible_iff d F K i).mpr
    (fun hidden => ((m.unknown_iff _ _ _ _).mp hidden).2 hk))

end Masks

variable [LE M] [LT M] [IsLinearOrder M] [OrderedRing M]

/-- Local execution witnesses for a symbol, projected to the component
of its sender. The prefix is a cut execution. The inside can compute the
outgoing symbol and the outside can replay its own recorded history. -/
structure Prefixes (m : Masks p) : Prop where
  laws : Laws p.H
  independent : ∀ d F, Split p.H [] (m.a d F) (m.b d F)
  projected : ∀ d F t, t ∈ p.symbol d →
    ∃ es, CutRun p.H (m.a d F) (m.b d F) [] (m.before t F) es
  boundary : ∀ d F t, t ∈ p.symbol d →
    join (m.traces d t F) (m.before t F) = m.traces d t F
  send : ∀ d F t, t ∈ p.symbol d →
    ZeroIO.ReplayWitness p.H (join (m.before t F) (m.a d F)) (p.payload t)
  replay : ∀ d F t, t ∈ p.symbol d →
    ZeroIO.ReplayWitness p.H (join (m.before t F) (m.b d F)) (m.traces d t F)

namespace Prefixes
variable {m : Masks p} (h : Prefixes m)

private theorem lowerCond (laws : Laws p.H) {u v : Mask} (hv : p.H (join u v) = p.H u)
    (y : Mask) : ZeroRecovery.cond p.H y u ≤ ZeroRecovery.cond p.H y v := by
  have dim := laws.diminish y v u
  have ex := extend laws hv y
  unfold ZeroRecovery.cond at dim
  rw [join_swap u y v] at ex
  rw [join_comm v u,ex,hv] at dim
  exact dim

include h
private theorem reveal {z a b : Mask} (start : Split p.H z a b)
    (K : Bits) (xs : List Nat)
    (sides : ∀ i ∈ xs, Has a (p.value i) ∨ Has b (p.value i)) :
    Split p.H (join z (p.given K xs)) a b := by
  induction xs with
  | nil => rw [given, join_zero]; exact start
  | cons i xs ih =>
    have prev := ih (fun j hj => sides j (List.mem_cons_of_mem _ hj))
    rw [given]
    cases hk : K i with
    | false =>
      change Split p.H (join z (join [] (p.given K xs))) a b
      exact prev
    | true =>
      change Split p.H (join z (join (p.value i) (p.given K xs))) a b
      rw [join_comm (p.value i),← join_assoc]
      cases sides i List.mem_cons_self with
      | inl ha => exact prev.send h.laws (congrArg p.H ((sndH _ _).trans ha))
      | inr hb => exact (prev.symm.send h.laws (congrArg p.H ((sndH _ _).trans hb))).symm

omit [LT M] [IsLinearOrder M] [OrderedRing M] in
private theorem knowsPrior (d t : Nat) (F : List Nat) (K : Bits) (ht : t ∈ p.symbol d) :
    Has (p.obs d t F K) (join (m.before t F) (p.given K p.ids)) := by
  rw [m.shape]
  exact ((fstH _ _).trans (h.boundary d F t ht)).both
    ((sndH _ _).trans (m.supplied d F K))

private theorem knowsRich (d t : Nat) (F : List Nat) (K : Bits) (ht : t ∈ p.symbol d) :
    let u := join (join (m.before t F) (p.given K p.ids)) (m.b d F)
    p.H (join u (p.obs d t F K)) = p.H u := by
  intro u
  rw [m.shape]
  apply joinRecovery h.laws
  · have sees : Has u (join (m.before t F) (m.b d F)) :=
      ((fstH _ _).trans (fstH _ _)).both (sndH _ _)
    exact composeRecovery h.laws (congrArg p.H sees)
      (ZeroIO.inputExact h.laws (h.replay d F t ht))
  · have sees : Has u (join (p.given K p.ids) (m.b d F)) :=
      ((fstH _ _).trans (sndH _ _)).both (sndH _ _)
    exact congrArg p.H (sees.trans (m.visibleInputs d F K))

/-- The key component observation can replace the chronological
conditioning pair without changing the charge. -/
theorem component (d t : Nat) (F : List Nat) (K : Bits) (ht : t ∈ p.symbol d) :
    p.chargeAt t (p.obs d t F K) =
      ZeroRecovery.cond p.H (p.payload t) (join (m.before t F) (p.given K p.ids)) := by
  obtain ⟨es,run⟩ := h.projected d F t ht
  have split := rectangle h.laws run (h.independent d F)
  have post := h.reveal split K p.ids (fun _ mem => m.party d F mem)
  let z := join (m.before t F) (p.given K p.ids)
  have sees : Has (join z (m.a d F)) (join (m.before t F) (m.a d F)) :=
    ((fstH _ _).trans (fstH _ _)).both (sndH _ _)
  have send := composeRecovery h.laws (congrArg p.H sees)
    (ZeroIO.inputExact h.laws (h.send d F t ht))
  have eq := ZeroLayers.cutReceipt h.laws post send
  apply le_antisymm
  · exact lowerCond h.laws (congrArg p.H (h.knowsPrior d t F K ht)) _
  · rw [← eq]
    exact lowerCond h.laws (h.knowsRich d t F K ht) _

/-- With no undisclosed source in the component, the observation
suffices to simulate the next sender. -/
theorem deterministic (d : Nat) (F : List Nat) (K : Bits)
    (none : ∀ i, ¬p.unknown d F K i) (t : Nat) (ht : t ∈ p.symbol d) :
    p.H (join (p.obs d t F K) (p.payload t)) = p.H (p.obs d t F K) := by
  have hs : Has (p.obs d t F K) (m.a d F) := by
    rw [m.shape]
    apply Has.trans (sndH _ _)
    apply hasInputs
    intro i hi _
    exact p.known _ _ hi ((m.visible_iff _ _ _ _).mpr (none i))
  have ex := ((h.knowsPrior d t F K ht).trans (fstH _ _)).both hs
  exact composeRecovery h.laws (congrArg p.H ex)
    (ZeroIO.inputExact h.laws (h.send d F t ht))

end Prefixes


omit [LE M] [LT M] [IsLinearOrder M] [OrderedRing M] in
private theorem sameSum (F : List Nat) {u v : Nat → M}
    (same : ∀ d ∈ F, u d = v d) : (F.map u).sum = (F.map v).sum := by
  induction F with
  | nil => rfl
  | cons d F ih =>
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,same d List.mem_cons_self,
      ih (fun e he => same e (List.mem_cons_of_mem d he))]

omit [LE M] [LT M] [IsLinearOrder M] [OrderedRing M] in
private theorem emptySum (F : List Nat) {u : Nat → M}
    (zero : ∀ d ∈ F, u d = 0) : (F.map u).sum = 0 := by
  induction F with
  | nil => rfl
  | cons d F ih =>
    rw [List.map_cons,List.sum_cons,zero d List.mem_cons_self,
      ih (fun e he => zero e (List.mem_cons_of_mem d he)),add_zero]

omit [LE M] [LT M] [IsLinearOrder M] [OrderedRing M] in
private theorem addOne {F : List Nat} {d : Nat} {u v : Nat → M} {c : M}
    (once : F.Nodup) (mem : d ∈ F) (row : u d = c + v d)
    (rest : ∀ e, e ≠ d → u e = v e) :
    (F.map u).sum = c + (F.map v).sum := by
  induction mem with
  | head F =>
    have disjoint := (List.pairwise_cons.mp once).1
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,row,add_assoc]
    rw [sameSum F (u := u) (v := v) (fun e he => rest e (Ne.symm (disjoint e he)))]
  | tail e mem ih =>
    have h := List.pairwise_cons.mp once
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,rest e (h.1 d mem),
      ih h.2,add_left_comm]

def subtotal (p : Data M) (F : List Nat) (K : Bits) (r : Nat → List Nat)
    (d : Nat) : M :=
  ((r d).map (fun t => p.chargeAt t (p.obs d t F K))).sum

namespace Prefixes
variable {m : Masks p} (h : Prefixes m)
include h

private theorem partialChain {F : List Nat} {r : Nat → List Nat} {v : Mask}
    (run : Weave p m.before F r v) (once : F.Nodup) (K : Bits) :
    (F.map (p.subtotal F K r)).sum + p.H (p.given K p.ids) =
      p.H (join v (p.given K p.ids)) := by
  induction run with
  | start r empty =>
    have hz : ∀ d ∈ F, p.subtotal F K r d = 0 := by
      intro d hd
      unfold subtotal
      rw [empty d hd]
      rfl
    rw [emptySum F hz,zero_add,zero_join]
  | @send r s v d t prev hd ht before add rest ih =>
    have row : p.subtotal F K s d = p.chargeAt t (p.obs d t F K) + p.subtotal F K r d := by
      unfold subtotal
      rw [add,List.map_cons,List.sum_cons]
    have other : ∀ e, e ≠ d → p.subtotal F K s e = p.subtotal F K r e := by
      intro e ne
      unfold subtotal
      rw [rest e ne]
    rw [addOne once hd row other,add_assoc,ih,h.component d t F K ht,before]
    unfold ZeroRecovery.cond
    rw [AddCommGroup.sub_add_cancel,join_swap v (p.payload t)]

/-- Each selected direction appears once in F, and all its events are
paid in order. No joint chain-rule identity is a premise. -/
theorem chain (F : List Nat) (once : F.Nodup) (K : Bits) :
    joint F K p.q + p.H (p.given K p.ids) = p.jointH F K :=
  h.partialChain (m.interleaved F) once K

end Prefixes


/-! ## Deriving the projected executions from local data -/

omit [CommRing M] [LE M] [LT M] [IsLinearOrder M] [OrderedRing M] in
private theorem combineInputs (K : Bits) (xs : List Nat) :
    join (p.given K xs) (p.given (fun i => !(K i)) xs) = p.given (fun _ => true) xs := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    rw [given,given,given]
    cases hk : K i with
    | true =>
      change join (join (p.value i) (p.given K xs))
        (join [] (p.given (fun i => !(K i)) xs)) = join (p.value i) _
      rw [zero_join,join_assoc,ih]
    | false =>
      change join (join [] (p.given K xs))
        (join (p.value i) (p.given (fun i => !(K i)) xs)) = join (p.value i) _
      rw [zero_join,← join_assoc,join_comm (p.given K xs) (p.value i),join_assoc,ih]

omit [LE M] [LT M] [IsLinearOrder M] [OrderedRing M] in
private theorem splitBill (K : Bits) (xs : List Nat) (rates : Nat → M) :
    bill xs (flag K) rates + bill xs (flag (fun i => !(K i))) rates =
      bill xs (flag (fun _ => true)) rates := by
  induction xs with
  | nil => exact zero_add _
  | cons i xs ih =>
    have pair : (flag K i : M) * rates i + flag (fun j => !(K j)) i * rates i =
        flag (fun _ => true) i * rates i := by
      unfold flag
      dsimp only
      cases hk : K i with
      | true =>
        change 1 * rates i + 0 * rates i = 1 * rates i
        rw [Semiring.zero_mul,add_zero]
      | false =>
        change 0 * rates i + 1 * rates i = 1 * rates i
        rw [Semiring.zero_mul,zero_add]
    change flag K i * rates i + bill xs (flag K) rates +
        (flag (fun j => !(K j)) i * rates i + bill xs (flag (fun j => !(K j))) rates) =
        flag (fun _ => true) i * rates i + bill xs (flag (fun _ => true)) rates
    rw [add_assoc,add_left_comm (bill xs (flag K) rates),← add_assoc,ih,pair]

/-- A schedule witness expressed entirely by chronological projections,
source independence, locality of senders and decoding. In particular, no
conditional independence at a nonempty prefix, projected CutRun, or
directional entropy identity is supplied. -/
structure Protocol (m : Masks p) : Prop where
  laws : Laws p.H
  sources : ∀ K, p.H (p.given K p.ids) = bill p.ids (flag K) p.r
  side : ∀ d F v, p.comp d F v ∨ ¬p.comp d F v
  here : ∀ d F, p.comp d F (p.sender d)
  prefixes : ∀ d F t, t ∈ p.symbol d → ∃ r, Weave p m.before F r (m.before t F)
  boundary : ∀ d F t, t ∈ p.symbol d →
    join (m.traces d t F) (m.before t F) = m.traces d t F
  replay : ∀ d F t, t ∈ p.symbol d →
    ZeroIO.ReplayWitness p.H (join (m.before t F) (m.b d F)) (m.traces d t F)
  sendInside : ∀ d F e t, t ∈ p.symbol e → p.comp d F (p.sender e) →
    ZeroIO.ReplayWitness p.H (join (m.before t F) (m.a d F)) (p.payload t)
  sendOutside : ∀ d F e t, t ∈ p.symbol e → ¬ p.comp d F (p.sender e) →
    ZeroIO.ReplayWitness p.H (join (m.before t F) (m.b d F)) (p.payload t)
  decodeInside : ∀ d F i, i ∈ p.ids → p.comp d F (p.dst i) →
    ZeroIO.ReplayWitness p.H (join (p.tape F) (m.a d F)) (p.value i)
  decodeOutside : ∀ d F i, i ∈ p.ids → ¬ p.comp d F (p.dst i) →
    ZeroIO.ReplayWitness p.H (join (p.tape F) (m.b d F)) (p.value i)

namespace Protocol
variable {m : Masks p} (h : Protocol m)
include h

omit [LT M] [IsLinearOrder M] [OrderedRing M] in
theorem independent (d : Nat) (F : List Nat) :
    Split p.H [] (m.a d F) (m.b d F) := by
  unfold Split Masks.a Masks.b Masks.outside
  rw [zero_join,zero_join,h.laws.zero,zero_add,combineInputs,
    h.sources,h.sources,h.sources,splitBill]

/-- Interleaving is encoded from the most recent event backwards.
The continuation reassembles a chronological two-party protocol. -/
theorem project (d : Nat) {F : List Nat} {r : Nat → List Nat} {v : Mask}
    (run : Weave p m.before F r v) :
    ∃ es, CutRun p.H (m.a d F) (m.b d F) [] v es := by
  suffices aux : ∀ q suffix,
      CutRun p.H (m.a d F) (m.b d F) v q suffix →
      ∃ es, CutRun p.H (m.a d F) (m.b d F) [] q es from aux v [] (CutRun.done _)
  induction run with
  | start => exact fun _ suffix ready => ⟨suffix,ready⟩
  | @send r s v e t prev hd ht before _ _ ih =>
    intro q suffix ready
    cases h.side d F (p.sender e) with
    | inl atLeft =>
      have send := ZeroIO.inputExact h.laws (h.sendInside d F e t ht atLeft)
      rw [before] at send
      exact ih q _ (CutRun.left send ready)
    | inr atRight =>
      have send := ZeroIO.inputExact h.laws (h.sendOutside d F e t ht atRight)
      rw [before] at send
      exact ih q _ (CutRun.right send ready)

theorem asPrefixes : Prefixes m where
  laws := h.laws
  independent := h.independent
  projected := by
    intro d F t ht
    obtain ⟨r,run⟩ := h.prefixes d F t ht
    exact h.project d run
  boundary := h.boundary
  send := fun d F t ht => h.sendInside d F d t ht (h.here d F)
  replay := h.replay

theorem entropy : p.Entropy where
  laws := h.laws
  unknown_iff := m.unknown_iff
  refineObs := m.refineObs
  deterministic := h.asPrefixes.deterministic
  independent := h.sources
  chain := h.asPrefixes.chain
  cut := by
    intro F i hi sep
    obtain ⟨d,diff⟩ := sep
    obtain ⟨es,run⟩ := h.project d (m.interleaved F)
    refine ⟨m.a d F,m.b d F,es,run,h.independent d F,?_,?_⟩
    · cases h.side d F (p.dst i) with
      | inl ht => exact ZeroIO.inputExact h.laws (h.decodeInside d F i hi ht)
      | inr ht =>
        cases h.side d F (p.src i) with
        | inl hs =>
          have ownA : Has (m.a d F) (p.value i) :=
            p.known _ _ hi ((m.inside_iff _ _ _).mpr hs)
          exact congrArg p.H ((sndH _ _).trans ownA)
        | inr hs =>
          exact False.elim (diff ⟨fun a => False.elim (hs a),fun b => False.elim (ht b)⟩)
    · cases h.side d F (p.dst i) with
      | inr ht => exact ZeroIO.inputExact h.laws (h.decodeOutside d F i hi ht)
      | inl ht =>
        have hs : ¬ p.comp d F (p.src i) := fun s => diff ⟨fun _ => ht,fun _ => s⟩
        have out : m.outside d F i = true := by
          unfold Masks.outside
          cases hbit : m.inside d F i with
          | false => rfl
          | true => exact False.elim (hs ((m.inside_iff _ _ _).mp hbit))
        have ownB : Has (m.b d F) (p.value i) := p.known _ _ hi out
        exact congrArg p.H ((sndH _ _).trans ownB)

end Protocol

#print axioms Masks.refineObs
#print axioms Prefixes.component
#print axioms Prefixes.deterministic
#print axioms Prefixes.chain
#print axioms Protocol.independent
#print axioms Protocol.project
#print axioms Protocol.entropy


/-! ## From one global schedule to both side replays

Events are indexed by time and carry a direction. A node's local view is
exactly its private messages and the symbols previously addressed to it.
For a selected set of directions F, only adjacency on unselected directions
is needed. In particular the protocol below has no replay hypotheses.
-/

def atVertex (nodes : Nat → Nat) (v : Nat) : Bits :=
  fun i => if nodes i = v then true else false

private theorem atVertexEq {nodes : Nat → Nat} {v i : Nat}
    (hv : atVertex nodes v i = true) : nodes i = v := by
  cases Nat.decEq (nodes i) v with
  | isTrue h => exact h
  | isFalse h => rw [atVertex,if_neg h] at hv; cases hv

def localView (p : Data M) (dir : Nat → Nat) (v : Nat) (ts : List Nat) : Mask :=
  join (p.given (atVertex p.src v) p.ids)
    (collect p.payload (atVertex (fun t => p.receiver (dir t)) v) ts)

private def inList (t : Nat) : (F : List Nat) → Decidable (t ∈ F)
  | [] => isFalse (fun h => by cases h)
  | d :: ds =>
    match Nat.decEq t d with
    | isTrue h => isTrue (h.symm ▸ List.mem_cons_self)
    | isFalse ne =>
      match inList t ds with
      | isTrue h => isTrue (List.mem_cons_of_mem d h)
      | isFalse no => isFalse (by
        intro mem
        cases mem with
        | head => exact ne rfl
        | tail _ h => exact no h)

def history (p : Data M) (dir : Nat → Nat) (F : List Nat) : List Nat → Mask
  | [] => []
  | t :: ts => @ite _ (dir t ∈ F) (inList (dir t) F)
      (join (history p dir F ts) (p.payload t)) (history p dir F ts)

/-- A single schedule in reverse chronological order. Its constructor
requires only the local functional dependence for the next send. -/
inductive Chronological (m : Masks p) (dir : Nat → Nat) : List Nat → Prop where
  | nil : Chronological m dir []
  | step {t : Nat} {ts : List Nat} (prev : Chronological m dir ts)
      (dirMem : t ∈ p.symbol (dir t))
      (prior : m.earlier t = ts)
      (send : let view := p.localView dir (p.sender (dir t)) ts
              p.H (join view (p.payload t)) = p.H view) :
      Chronological m dir (t :: ts)

/-- These are structural graph properties, local encoding and zero error
at each destination. The boundary consists of all selected directions.
The component may be a weak component when selected directions are not
closed under reversal. -/
structure Network (m : Masks p) where
  dir : Nat → Nat
  events : List Nat
  laws : Laws p.H
  sources : ∀ K, p.H (p.given K p.ids) = bill p.ids (flag K) p.r
  side : ∀ d F v, p.comp d F v ∨ ¬p.comp d F v
  here : ∀ d F, p.comp d F (p.sender d)
  deleted : ∀ d F t, dir t ∈ F → ¬p.comp d F (m.tag t)
  retained : ∀ d F t, dir t ∉ F →
    (p.comp d F (p.sender (dir t)) ↔ p.comp d F (p.receiver (dir t))) ∧
    (p.comp d F (m.tag t) ↔ p.comp d F (p.sender (dir t)))
  localRun : Chronological m dir events
  listed : ∀ e t, t ∈ p.symbol e → t ∈ events ∧ dir t = e
  past : ∀ t F, m.before t F = p.history dir F (m.earlier t)
  full : ∀ F, p.tape F = p.history dir F events
  decoded : ∀ i ∈ p.ids,
    let view := p.localView dir (p.dst i) events
    p.H (join view (p.value i)) = p.H view

namespace Network
variable {m : Masks p} (g : Network m)

omit [CommRing M] [LE M] [LT M] [IsLinearOrder M] [OrderedRing M] in
private theorem inCollect {f : Nat → Mask} {k : Bits} {xs : List Nat} {t : Nat}
    (ht : t ∈ xs) (hk : k t = true) : Has (collect f k xs) (f t) := by
  induction ht with
  | head => rw [collect,if_pos hk]; exact fstH _ _
  | tail i _ ih => rw [collect]; exact (sndH _ _).trans ih

private theorem recoverCollect {k : Bits} {xs : List Nat} {z : Mask} (laws : Laws p.H)
    (each : ∀ t ∈ xs, k t = true → p.H (join z (p.payload t)) = p.H z) :
    p.H (join z (collect p.payload k xs)) = p.H z := by
  induction xs with
  | nil => rw [collect,join_zero]
  | cons t ts ih =>
    rw [collect]
    apply joinRecovery laws _ (ih (fun j hj => each j (List.mem_cons_of_mem t hj)))
    cases hk : k t with
    | true => exact each t List.mem_cons_self hk
    | false => exact congrArg p.H (join_zero z)

/- A decoded mask has a one-state local witness after all of its
underlying symbols have been computed. -/
omit [CommRing M] [LE M] [LT M] [IsLinearOrder M] [OrderedRing M] in
private theorem afterReplay {z y : Mask} (h : p.H (join z y) = p.H z) :
    ZeroIO.ReplayWitness p.H z y := by
  refine ⟨[z],[z],[],[],ZeroIO.LocalRun.done _,?_,?_,?_⟩
  · intro x hx
    cases hx with
    | head => exact congrArg p.H (join_self z)
    | tail _ hin => cases hin
  · intro e hmem
    cases hmem
  · change p.H (join (join z []) y) = p.H (join z [])
    rw [join_zero,h]

include g

omit [LT M] [IsLinearOrder M] [OrderedRing M] in
private theorem localBefore {t e : Nat} (ht : t ∈ p.symbol e) :
    Chronological m g.dir (m.earlier t) ∧
    (let view := p.localView g.dir (p.sender e) (m.earlier t)
     p.H (join view (p.payload t)) = p.H view) := by
  obtain ⟨mem,dir⟩ := g.listed _ _ ht
  rw [← dir]
  have run := g.localRun
  generalize g.events = ts at mem run
  induction run with
  | nil => cases mem
  | @step j js prior hj whenSent send ih =>
    cases mem with
    | head => rw [whenSent]; exact ⟨prior,send⟩
    | tail _ inTail => exact ih inTail

omit [LT M] [IsLinearOrder M] [OrderedRing M] in
theorem weave (F : List Nat) {ts : List Nat} (run : Chronological m g.dir ts) :
    ∃ r, Weave p m.before F r (p.history g.dir F ts) := by
  induction run with
  | nil => exact ⟨fun _ => [],Weave.start _ (fun _ _ => rfl)⟩
  | @step t ts prior ht whenSent send ih =>
    obtain ⟨r,h⟩ := ih
    rw [history]
    haveI dec := inList (g.dir t) F
    cases inList (g.dir t) F with
    | isFalse no => rw [if_neg no]; exact ⟨r,h⟩
    | isTrue yes =>
      rw [if_pos yes]
      refine ⟨fun e => if e = g.dir t then t :: r e else r e,
        Weave.send h yes ht ?_ ?_ ?_⟩
      · rw [g.past,whenSent]
      · exact if_pos rfl
      · intro e ne
        exact if_neg ne

omit [LT M] [IsLinearOrder M] [OrderedRing M] in
theorem coverage (d : Nat) (F ts : List Nat) :
    join (collect p.payload (m.remote d F) ts) (p.history g.dir F ts) =
      collect p.payload (m.remote d F) ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    have old : Has (collect p.payload (m.remote d F) (t :: ts)) (p.history g.dir F ts) := by
      rw [collect]
      exact (sndH _ _).trans ih
    rw [history]
    haveI dec := inList (g.dir t) F
    cases inList (g.dir t) F with
    | isFalse no => rw [if_neg no]; exact old
    | isTrue yes =>
      rw [if_pos yes]
      exact old.both (inCollect List.mem_cons_self
        ((m.remote_iff d F t).mpr (g.deleted d F t yes)))

/-- Uniform treatment of the component and its complement. -/
structure Region (d : Nat) (F : List Nat) (inside : Nat → Prop) (inputs : Mask) : Prop where
  source : ∀ i ∈ p.ids, inside (p.src i) → join inputs (p.value i) = inputs
  across : ∀ t, g.dir t ∉ F → inside (p.receiver (g.dir t)) → inside (p.sender (g.dir t))
  tagged : ∀ t, g.dir t ∉ F → inside (m.tag t) → inside (p.sender (g.dir t))

variable {d : Nat} {F : List Nat} {side : Nat → Prop} {inputs : Mask}

omit [LT M] [IsLinearOrder M] [OrderedRing M] in
private theorem interior (d : Nat) (F : List Nat) :
    g.Region d F (p.comp d F) (m.a d F) where
  source := fun i hi mem => p.known _ _ hi ((m.inside_iff d F i).mpr mem)
  across := fun t ht => (g.retained d F t ht).1.mpr
  tagged := fun t ht => (g.retained d F t ht).2.mp

omit [LT M] [IsLinearOrder M] [OrderedRing M] in
private theorem exterior (d : Nat) (F : List Nat) :
    g.Region d F (fun v => ¬p.comp d F v) (m.b d F) where
  source := by
    intro i hi outside
    have out : m.outside d F i = true := by
      unfold Masks.outside
      cases hbit : m.inside d F i with
      | false => rfl
      | true => exact False.elim (outside ((m.inside_iff _ _ _).mp hbit))
    exact p.known _ _ hi out
  across := fun t ht no sender => no ((g.retained d F t ht).1.mp sender)
  tagged := fun t ht no sender => no ((g.retained d F t ht).2.mpr sender)

private theorem localInfo (S : g.Region d F side inputs) {ts : List Nat} {z : Mask}
    (init : Has z inputs)
    (prev : ∀ t ∈ ts, side (p.receiver (g.dir t)) →
      p.H (join z (p.payload t)) = p.H z)
    {v : Nat} (mem : side v) :
    p.H (join z (p.localView g.dir v ts)) = p.H z := by
  apply joinRecovery g.laws
  · apply congrArg p.H
    apply hasInputs
    intro i hi atV
    have eq : p.src i = v := atVertexEq atV
    exact init.trans (S.source i hi (eq.symm ▸ mem))
  · apply recoverCollect g.laws
    intro t ht atV
    have eq : p.receiver (g.dir t) = v := atVertexEq atV
    exact prev t ht (eq.symm ▸ mem)

/-- Induction over the network schedule. On either side every symbol
received or tagged there is a function of the local sources and cut tape. -/
theorem replay (S : g.Region d F side inputs) {ts : List Nat}
    (run : Chronological m g.dir ts) {z : Mask}
    (init : Has z inputs) (cut : Has z (p.history g.dir F ts)) :
    ∀ t ∈ ts, side (p.receiver (g.dir t)) ∨ side (m.tag t) →
      p.H (join z (p.payload t)) = p.H z := by
  induction run with
  | nil => intro t ht; cases ht
  | @step t ts old ht prior send ih =>
    rw [history] at cut
    haveI dec := inList (g.dir t) F
    cases inList (g.dir t) F with
    | isTrue yes =>
      rw [if_pos yes] at cut
      intro j hj mem
      cases hj with
      | head => exact congrArg p.H (cut.trans (sndH _ _))
      | tail _ inTail => exact ih (cut.trans (fstH _ _)) _ inTail mem
    | isFalse no =>
      rw [if_neg no] at cut
      intro j hj mem
      cases hj with
      | head =>
        have sender : side (p.sender (g.dir t)) :=
          mem.elim (S.across t no) (S.tagged t no)
        exact composeRecovery g.laws
          (g.localInfo S (ts := ts) init
            (fun e he hr => ih cut e he (Or.inl hr)) sender) send
      | tail _ inTail => exact ih cut _ inTail mem

private theorem currentView (S : g.Region d F side inputs) {ts : List Nat}
    (run : Chronological m g.dir ts) {v : Nat} (mem : side v) :
    let z := join (p.history g.dir F ts) inputs
    p.H (join z (p.localView g.dir v ts)) = p.H z := by
  apply g.localInfo S (sndH _ _)
  · intro t ht hr
    exact g.replay S run (sndH _ _) (fstH _ _) t ht (Or.inl hr)
  · exact mem

private theorem transmission (S : g.Region d F side inputs) {e t : Nat}
    (ht : t ∈ p.symbol e) (mem : side (p.sender e)) :
    ZeroIO.ReplayWitness p.H (join (m.before t F) inputs) (p.payload t) := by
  obtain ⟨prior,send⟩ := g.localBefore ht
  rw [g.past]
  exact afterReplay (composeRecovery g.laws (g.currentView S prior mem) send)

private theorem demand (S : g.Region d F side inputs) {i : Nat}
    (hi : i ∈ p.ids) (mem : side (p.dst i)) :
    ZeroIO.ReplayWitness p.H (join (p.tape F) inputs) (p.value i) := by
  rw [g.full]
  exact afterReplay (composeRecovery g.laws (g.currentView S g.localRun mem) (g.decoded i hi))

theorem protocol : Protocol m where
  laws := g.laws
  sources := g.sources
  side := g.side
  here := g.here
  prefixes := by
    intro d F t ht
    rw [g.past]
    exact g.weave F (g.localBefore ht).1
  boundary := by
    intro d F t ht
    rw [g.past]
    exact g.coverage d F (m.earlier t)
  replay := by
    intro d F t ht
    rw [g.past]
    apply afterReplay
    apply recoverCollect g.laws
    intro j hj remote
    exact g.replay (g.exterior d F) (g.localBefore ht).1 (sndH _ _) (fstH _ _)
      j hj (Or.inr ((m.remote_iff _ _ _).mp remote))
  sendInside := fun d F _ _ => g.transmission (g.interior d F)
  sendOutside := fun d F _ _ => g.transmission (g.exterior d F)
  decodeInside := fun d F _ => g.demand (g.interior d F)
  decodeOutside := fun d F _ => g.demand (g.exterior d F)

theorem entropy : p.Entropy := g.protocol.entropy

#print axioms weave
#print axioms coverage
#print axioms replay
#print axioms protocol
#print axioms entropy


end Network

/-! ## Obtaining the interleaving witness

The next constructor takes ordinary lists, including the original time
ordering. It needs no auxiliary projected executions or interleavings.
-/

def directions (dir : Nat → Nat) (d : Nat) : List Nat → List Nat
  | [] => []
  | t :: ts => if dir t = d then t :: directions dir d ts else directions dir d ts

inductive Timed (p : Data M) (dir : Nat → Nat) (earlier : Nat → List Nat) :
    List Nat → Prop where
  | nil : Timed p dir earlier []
  | step {t : Nat} {ts : List Nat} (prev : Timed p dir earlier ts)
      (prior : earlier t = ts)
      (send : let view := p.localView dir (p.sender (dir t)) ts
              p.H (join view (p.payload t)) = p.H view) :
      Timed p dir earlier (t :: ts)

/-- A network presentation in terms of a single schedule. The given
table of directional events is the filter of that list, and observation
and tape masks are explicitly specified from the graph. -/
structure Schedule (p : Data M) where
  dir : Nat → Nat
  events : List Nat
  earlier : Nat → List Nat
  tag : Nat → Nat
  remote : Nat → List Nat → Bits
  inside : Nat → List Nat → Bits
  visible : Nat → List Nat → Bits → Bits
  remote_iff : ∀ d F t, remote d F t = true ↔ ¬ p.comp d F (tag t)
  inside_iff : ∀ d F i, inside d F i = true ↔ p.comp d F (p.src i)
  unknown_iff : ∀ d F K i, p.unknown d F K i ↔ p.comp d F (p.src i) ∧ K i ≠ true
  visible_iff : ∀ d F K i, visible d F K i = true ↔ ¬p.unknown d F K i
  shape : ∀ d t F K, p.obs d t F K =
    join (collect p.payload (remote d F) (earlier t)) (p.given (visible d F K) p.ids)
  listed : ∀ d, p.symbol d = directions dir d events
  full : ∀ F, p.tape F = p.history dir F events
  side : ∀ d F v, p.comp d F v ∨ ¬p.comp d F v
  here : ∀ d F, p.comp d F (p.sender d)
  deleted : ∀ d F t, dir t ∈ F → ¬p.comp d F (tag t)
  retained : ∀ d F t, dir t ∉ F →
    (p.comp d F (p.sender (dir t)) ↔ p.comp d F (p.receiver (dir t))) ∧
    (p.comp d F (tag t) ↔ p.comp d F (p.sender (dir t)))
  laws : Laws p.H
  sources : ∀ K, p.H (p.given K p.ids) = bill p.ids (flag K) p.r
  run : Timed p dir earlier events
  decoded : ∀ i ∈ p.ids,
    let view := p.localView dir (p.dst i) events
    p.H (join view (p.value i)) = p.H view

namespace Schedule

private theorem filterMem {dir : Nat → Nat} {d t : Nat} {ts : List Nat} :
    t ∈ directions dir d ts ↔ t ∈ ts ∧ dir t = d := by
  induction ts with
  | nil =>
    constructor
    · intro h; cases h
    · intro h; cases h.1
  | cons i ts ih =>
    rw [directions]
    cases Nat.decEq (dir i) d with
    | isTrue yes =>
      rw [if_pos yes]
      constructor
      · intro h
        cases h with
        | head => exact ⟨List.mem_cons_self,yes⟩
        | tail _ ht =>
          obtain ⟨a,b⟩ := ih.mp ht
          exact ⟨List.mem_cons_of_mem _ a,b⟩
      · intro h
        cases h.1 with
        | head => exact List.mem_cons_self
        | tail _ ht => exact List.mem_cons_of_mem _ (ih.mpr ⟨ht,h.2⟩)
    | isFalse no =>
      rw [if_neg no]
      constructor
      · intro h
        obtain ⟨a,b⟩ := ih.mp h
        exact ⟨List.mem_cons_of_mem _ a,b⟩
      · intro h
        cases h.1 with
        | head => exact False.elim (no h.2)
        | tail _ ht => exact ih.mpr ⟨ht,h.2⟩

variable (s : Schedule p)
def before (t : Nat) (F : List Nat) : Mask := p.history s.dir F (s.earlier t)

include s
omit [LT M] [IsLinearOrder M] [OrderedRing M] in
private theorem asListed {t : Nat} (ht : t ∈ s.events) : t ∈ p.symbol (s.dir t) := by
  rw [s.listed]
  exact filterMem.mpr ⟨ht,rfl⟩

omit [LT M] [IsLinearOrder M] [OrderedRing M] in
private theorem interleavePrefix (F : List Nat) {ts : List Nat}
    (run : Timed p s.dir s.earlier ts) (sub : ∀ t ∈ ts, t ∈ s.events)
    (r : Nat → List Nat) (same : ∀ e ∈ F, r e = directions s.dir e ts) :
    Weave p s.before F r (p.history s.dir F ts) := by
  induction run generalizing r with
  | nil => exact Weave.start _ same
  | @step t ts prev prior send ih =>
    have old : ∀ t ∈ ts, t ∈ s.events := fun j hj => sub j (List.mem_cons_of_mem _ hj)
    have keep : ∀ e ∈ F, e ≠ s.dir t → r e = directions s.dir e ts := by
      intro e he ne
      rw [same e he,directions,if_neg (Ne.symm ne)]
    rw [history]
    haveI dec := inList (s.dir t) F
    cases inList (s.dir t) F with
    | isFalse no =>
      rw [if_neg no]
      apply ih old r
      intro e he
      exact keep e he (fun eq => no (eq ▸ he))
    | isTrue yes =>
      rw [if_pos yes]
      let q := fun e => if e = s.dir t then directions s.dir e ts else r e
      have correct : ∀ e ∈ F, q e = directions s.dir e ts := by
        intro e he
        unfold q
        cases Nat.decEq e (s.dir t) with
        | isTrue eq => rw [if_pos eq]
        | isFalse ne => rw [if_neg ne,keep e he ne]
      refine Weave.send (ih old q correct) yes (s.asListed (sub t List.mem_cons_self)) ?_ ?_ ?_
      · rw [before,prior]
      · rw [same _ yes,directions,if_pos rfl,correct _ yes]
      · intro e ne
        exact (if_neg ne).symm

omit [LT M] [IsLinearOrder M] [OrderedRing M] in
theorem interleaved (F : List Nat) :
    Weave p s.before F p.symbol (p.tape F) := by
  rw [s.full]
  exact s.interleavePrefix F s.run (fun _ ht => ht) p.symbol (fun e _ => s.listed e)

def masks : Masks p where
  before := s.before
  earlier := s.earlier
  tag := s.tag
  remote := s.remote
  inside := s.inside
  visible := s.visible
  remote_iff := s.remote_iff
  inside_iff := s.inside_iff
  unknown_iff := s.unknown_iff
  visible_iff := s.visible_iff
  shape := s.shape
  interleaved := s.interleaved

omit [LT M] [IsLinearOrder M] [OrderedRing M] in
private theorem chronology {ts : List Nat} (run : Timed p s.dir s.earlier ts)
    (sub : ∀ t ∈ ts, t ∈ s.events) : Chronological s.masks s.dir ts := by
  induction run with
  | nil => exact .nil
  | step _ prior send ih =>
    exact .step (ih (fun j hj => sub j (List.mem_cons_of_mem _ hj)))
      (s.asListed (sub _ List.mem_cons_self)) prior send

def network : Network s.masks where
  dir := s.dir
  events := s.events
  laws := s.laws
  sources := s.sources
  side := s.side
  here := s.here
  deleted := s.deleted
  retained := s.retained
  localRun := s.chronology s.run (fun _ ht => ht)
  listed := by
    intro e t ht
    rw [s.listed] at ht
    exact filterMem.mp ht
  past := fun _ _ => rfl
  full := s.full
  decoded := s.decoded

/-- All entropy properties used in the directional bound follow from a
single scheduled code with deterministic encoding and zero error. -/
theorem entropy : p.Entropy := s.network.entropy

#print axioms interleaved
#print axioms network
#print axioms entropy
end Schedule

end NCC41.Paper.Constructive.Data
