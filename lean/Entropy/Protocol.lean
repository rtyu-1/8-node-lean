import Entropy.MaskLaw

/-!
# From a finite causal network protocol to chronological entropy accounting

A mask selects a finite tuple of observations on a finite probability space.
Node, message, direction and event names are natural numbers. Each direction
of a physical link has its own name, even for parallel links. The events
are numbered from zero. Each local hypothesis is stated pointwise; in
particular no entropy identity is part of the definition of an execution.
-/

noncomputable section
open scoped Classical
open NCC41.ZeroRecovery NCC41.Paper NCC41.Paper.Bound NCC41.Paper.Constructive

namespace PaperTools

structure Diagram where
  ids : List Nat
  ids_unique : ids.Nodup
  arcs : List Nat
  src : Nat → Nat
  dst : Nat → Nat
  sender : Nat → Nat
  receiver : Nat → Nat
  length : Nat
  dir : Nat → Nat
  used : ∀ t < length, dir t ∈ arcs
  value : Nat → Mask
  payload : Nat → Mask

variable {Ω : Type} [Fintype Ω]

/-- Independence in terms of fiber probabilities. We test a single source
against any subtuple of the other sources. Null fibers are permitted. -/
def IndependentInputs (g : Diagram) (μ : Law Ω) (v : Nat → Ω → Nat) : Prop :=
  ∀ i ∈ g.ids, ∀ J : List Nat, J ⊆ g.ids → i ∉ J → ∀ (K : Bits) (ω : Ω),
    let other := Data.collect g.value K J
    mass μ (agree v (join (g.value i) other)) ω =
      mass μ (agree v (g.value i)) ω * mass μ (agree v other) ω

/-- Agreeing on all local input values and on all symbols received before
a send forces agreement on the new symbol. -/
structure Executes (g : Diagram) (μ : Law Ω) (v : Nat → Ω → Nat) : Prop where
  independent : IndependentInputs g μ v
  send : ∀ t < g.length, ∀ a b,
    (∀ i ∈ g.ids, g.src i = g.sender (g.dir t) → agree v (g.value i) a b) →
    (∀ j < t, g.receiver (g.dir j) = g.sender (g.dir t) → agree v (g.payload j) a b) →
    agree v (g.payload t) a b
  decode : ∀ i ∈ g.ids, ∀ a b,
    (∀ k ∈ g.ids, g.src k = g.dst i → agree v (g.value k) a b) →
    (∀ j < g.length, g.receiver (g.dir j) = g.dst i → agree v (g.payload j) a b) →
    agree v (g.value i) a b

namespace Diagram

variable (g : Diagram)

/-- Physical vertices and direction tags use disjoint names. -/
def node (x : Nat) := 2 * x
def marker (d : Nat) := 2 * d + 1

/-- Extend the endpoint table with harmless self-loops outside the finite
list of directions. No such direction occurs in the execution. -/
def target (e : Nat) := if e ∈ g.arcs then g.receiver e else g.sender e

/-- Ordinary undirected reachability after removing the directions in F. -/
inductive Reach (g : Diagram) (F : List Nat) (x : Nat) : Nat → Prop
  | root : Reach g F x x
  | forward {e : Nat} (listed : e ∈ g.arcs) (kept : e ∉ F)
      (prev : Reach g F x (g.sender e)) : Reach g F x (g.receiver e)
  | backward {e : Nat} (listed : e ∈ g.arcs) (kept : e ∉ F)
      (prev : Reach g F x (g.receiver e)) : Reach g F x (g.sender e)

/-- The physical part of a component is exactly ordinary reachability.
A surviving direction's tag belongs to the same component as its ends. -/
def comp (d : Nat) (F : List Nat) (y : Nat) : Prop :=
  (∃ x, y = node x ∧ g.Reach F (g.sender d) x) ∨
  (∃ e, y = marker e ∧ e ∉ F ∧ g.Reach F (g.sender d) (g.sender e))

theorem comp_node (d : Nat) (F : List Nat) (x : Nat) :
    g.comp d F (node x) ↔ g.Reach F (g.sender d) x := by
  constructor
  · rintro (⟨y,h,r⟩ | ⟨e,h,_,_⟩)
    · have : x = y := by unfold node at h; omega
      exact this.symm ▸ r
    · unfold node marker at h; omega
  · exact fun r => Or.inl ⟨x,rfl,r⟩

theorem comp_marker (d : Nat) (F : List Nat) (e : Nat) :
    g.comp d F (marker e) ↔ e ∉ F ∧ g.comp d F (node (g.sender e)) := by
  rw [comp_node]
  constructor
  · rintro (⟨x,h,_⟩ | ⟨j,h,hj,r⟩)
    · unfold marker node at h; omega
    · have : e = j := by unfold marker at h; omega
      subst j; exact ⟨hj,r⟩
  · exact fun r => Or.inr ⟨e,rfl,r⟩

theorem retained (d : Nat) (F : List Nat) (e : Nat) (he : e ∉ F) :
    g.comp d F (node (g.sender e)) ↔ g.comp d F (node (g.target e)) := by
  rw [comp_node,comp_node,target]
  by_cases h : e ∈ g.arcs
  · rw [if_pos h]; exact ⟨.forward h he, .backward h he⟩
  · rw [if_neg h]

def earlier (t : Nat) : List Nat := (List.range t).reverse
def events := earlier g.length

def tape (F : List Nat) : List Nat → Mask
  | [] => []
  | t :: ts =>
    if g.dir t ∈ F then join (tape F ts) (g.payload t) else tape F ts

def remote (d : Nat) (F : List Nat) : Bits :=
  fun t => decide (¬g.comp d F (marker (g.dir t)))
def inside (d : Nat) (F : List Nat) : Bits :=
  fun i => decide (g.comp d F (node (g.src i)))
def unknown (d : Nat) (F : List Nat) (K : Bits) (i : Nat) : Prop :=
  g.comp d F (node (g.src i)) ∧ K i ≠ true
def visible (d : Nat) (F : List Nat) (K : Bits) : Bits :=
  fun i => decide (¬g.unknown d F K i)

def data (μ : Law Ω) (v : Nat → Ω → Nat) : Data ℝ where
  ids := g.ids
  src := fun i => node (g.src i)
  dst := fun i => node (g.dst i)
  sender := fun d => node (g.sender d)
  receiver := fun d => node (g.target d)
  comp := g.comp
  unknown := g.unknown
  symbol := fun d => Data.directions g.dir d g.events
  obs := fun d t F K =>
    join (Data.collect g.payload (g.remote d F) (earlier t))
      (Data.collect g.value (g.visible d F K) g.ids)
  tape := fun F => g.tape F g.events
  value := g.value
  payload := g.payload
  H := ent μ v
  r := fun i => ent μ v (g.value i)

variable (μ : Law Ω) (v : Nat → Ω → Nat)

theorem given_eq (K : Bits) (I : List Nat) :
    (g.data μ v).given K I = Data.collect g.value K I := by
  induction I with
  | nil => rfl
  | cons i is ih => rw [Data.given,Data.collect,ih]; rfl

theorem tape_eq (F ts : List Nat) :
    g.tape F ts = (g.data μ v).history g.dir F ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    rw [tape, Data.history,ih]
    by_cases h : g.dir t ∈ F
    · rw [if_pos h, if_pos h]; rfl
    · rw [if_neg h, if_neg h]

end Diagram

/-- Entropy is additive under multiplication of pointwise fiber masses. -/
theorem ent_product (μ : Law Ω) (v : Nat → Ω → Nat) (x y : Mask)
    (ind : ∀ a, mass μ (agree v (join x y)) a =
      mass μ (agree v x) a * mass μ (agree v y) a) :
    ent μ v (join x y) = ent μ v x + ent μ v y := by
  unfold ent H
  rw [← add_div, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  rcases (μ.nonneg a).eq_or_lt with h | h
  · rw [← h,zero_mul,zero_mul,zero_mul,zero_add]
  · have hx := mass_pos μ (agree_equiv v x) h
    have hy := mass_pos μ (agree_equiv v y) h
    rw [ind a,Real.log_mul hx.ne' hy.ne', neg_add,mul_add]

namespace Executes
open Diagram
variable {g : Diagram} {μ : Law Ω} {v : Nat → Ω → Nat} (h : Executes g μ v)

include h in
theorem inputs (K : Bits) :
    (g.data μ v).H ((g.data μ v).given K (g.data μ v).ids) =
      bill (g.data μ v).ids (flag K) (g.data μ v).r := by
  rw [Diagram.given_eq]
  suffices aux : ∀ J : List Nat, J ⊆ g.ids → J.Nodup →
      ent μ v (Data.collect g.value K J) =
        bill J (flag K) (fun i => ent μ v (g.value i)) from
    aux g.ids (fun _ h' => h') g.ids_unique
  intro J
  induction J with
  | nil => intro _ _; exact (ent_laws μ v).zero
  | cons i J ih =>
    intro sub nodup
    have rest : J ⊆ g.ids := fun _ hj => sub (List.mem_cons_of_mem i hj)
    obtain ⟨fresh,distinct⟩ := List.nodup_cons.mp nodup
    have split := h.independent i (sub List.mem_cons_self) J rest fresh K
    have tailEq := ih rest distinct
    rw [Data.collect]
    change ent μ v _ = bitVal (K i) * ent μ v (g.value i) +
      bill J (flag K) (fun j => ent μ v (g.value j))
    rw [← tailEq]
    cases K i with
    | false =>
      change ent μ v (join [] _) = (0 : ℝ) * _ + _
      rw [zero_join,zero_mul,zero_add]
    | true =>
      change ent μ v (join (g.value i) _) = (1 : ℝ) * _ + _
      rw [one_mul]
      exact ent_product μ v _ _ split

omit [Fintype Ω] in
theorem collect_member (v : Nat → Ω → Nat) (a b : Ω) {f : Nat → Mask} {k : Bits}
    {xs : List Nat} {i : Nat} (hi : i ∈ xs) (hk : k i = true)
    (h : agree v (Data.collect f k xs) a b) : agree v (f i) a b := by
  induction hi with
  | head =>
    rw [Data.collect, if_pos hk] at h
    exact ((agree_join _ _ _ _ _).mp h).1
  | tail _ _ ih =>
    rw [Data.collect] at h
    exact ih (((agree_join _ _ _ _ _).mp h).2)

theorem local_agreement {n w : Nat} {a b : Ω}
    (hn : n ≤ g.length) (sameView : agree v
      ((g.data μ v).localView g.dir (node w) (earlier n)) a b) :
    (∀ i ∈ g.ids, g.src i = w → agree v (g.value i) a b) ∧
    (∀ j < n, g.receiver (g.dir j) = w → agree v (g.payload j) a b) := by
  rw [Data.localView,Diagram.given_eq,agree_join] at sameView
  constructor
  · intro i hi eq
    apply collect_member v a b hi _ sameView.1
    change Data.atVertex (fun k => node (g.src k)) (node w) i = true
    exact if_pos (congrArg node eq)
  · intro j hj eq
    have mem : j ∈ earlier n := List.mem_reverse.mpr (List.mem_range.mpr hj)
    apply collect_member v a b mem _ sameView.2
    change Data.atVertex (fun k => node (g.target (g.dir k))) (node w) j = true
    have target_eq : g.target (g.dir j) = w := by
      rw [target,if_pos (g.used j (lt_of_lt_of_le hj hn)),eq]
    exact if_pos (congrArg node target_eq)

include h in
theorem timed (n : Nat) (hn : n ≤ g.length) :
    Data.Timed (g.data μ v) g.dir earlier (earlier n) := by
  induction n with
  | zero => exact .nil
  | succ n ih =>
    have before : n < g.length := hn
    have old := Nat.le_of_lt before
    have next : earlier (n+1) = n :: earlier n := by
      simp only [earlier,List.range_succ,List.reverse_append,List.reverse_singleton,
        List.singleton_append]
    rw [next]
    apply Data.Timed.step (ih old) rfl
    apply ent_known μ v
    intro a b view
    have sides := local_agreement (g := g) (μ := μ) (v := v)
      (w := g.sender (g.dir n)) old view
    exact h.send n before a b sides.1 sides.2

/-- The full auxiliary schedule follows from the finite protocol. -/
def schedule : (g.data μ v).Schedule where
  dir := g.dir
  events := g.events
  earlier := earlier
  tag := fun t => marker (g.dir t)
  remote := g.remote
  inside := g.inside
  visible := g.visible
  remote_iff := by intro d F t; exact decide_eq_true_iff
  inside_iff := by intro d F i; exact decide_eq_true_iff
  unknown_iff := by intros; rfl
  visible_iff := by intro d F K i; exact decide_eq_true_iff
  shape := by intro d t F K; rw [Diagram.given_eq]; rfl
  listed := by intros; rfl
  full := fun F => g.tape_eq μ v F g.events
  side := by intros; exact Classical.em _
  here := fun d F => (g.comp_node d F (g.sender d)).mpr .root
  deleted := fun d F t mem hc => ((g.comp_marker d F (g.dir t)).mp hc).1 mem
  retained := fun d F t omitDir =>
    ⟨g.retained d F _ omitDir,
      ⟨fun hc => ((g.comp_marker d F (g.dir t)).mp hc).2,
       fun hc => (g.comp_marker d F (g.dir t)).mpr ⟨omitDir,hc⟩⟩⟩
  laws := ent_laws μ v
  sources := h.inputs
  run := h.timed g.length le_rfl
  decoded := by
    intro i hi
    apply ent_known μ v
    intro a b view
    have sides := local_agreement (g := g) (μ := μ) (v := v)
      (w := g.dst i) le_rfl view
    exact h.decode i hi a b sides.1 sides.2

include h in
theorem entropy : (g.data μ v).Entropy := h.schedule.entropy

end Executes

#print axioms Executes.inputs
#print axioms Executes.timed
#print axioms Executes.schedule
#print axioms Executes.entropy

end PaperTools

namespace PaperTools
open Diagram

variable {Ω : Type} [Fintype Ω] {g : Diagram} {μ : Law Ω} {v : Nat → Ω → Nat}

/-- Compute the charge for a direction by the paper's chronological formula.
The conditioning variables are precisely the previous tape of the listed
directions and the selected source messages. -/
theorem Executes.q_eq_tape (h : Executes g μ v) (d : Nat) (F : List Nat) (K : Bits) :
    (g.data μ v).q d F K =
      ((Data.directions g.dir d g.events).map fun t =>
         let past := join (g.tape F (earlier t)) (Data.collect g.value K g.ids)
         ent μ v (join past (g.payload t)) - ent μ v past).sum := by
  unfold Data.q
  apply congrArg List.sum
  apply List.map_congr_left
  intro t ht
  have term := h.schedule.network.protocol.asPrefixes.component d t F K ht
  rw [Diagram.given_eq] at term
  dsimp only
  rw [g.tape_eq μ v]
  exact term

namespace Diagram

/-- Ordinary subgraph inclusion, including the retained edges in the
component, not just inclusion of its vertices. -/
def Subcomponent (g : Diagram) (d : Nat) (F G : List Nat) : Prop :=
  (∀ x, g.Reach F (g.sender d) x → g.Reach G (g.sender d) x) ∧
  ∀ e ∈ g.arcs, e ∉ F → g.Reach F (g.sender d) (g.sender e) → e ∉ G

theorem component_inclusion (g : Diagram) (d : Nat) (F G : List Nat) (hG : G ⊆ g.arcs) :
    (∀ v, g.comp d F v → g.comp d G v) ↔ g.Subcomponent d F G := by
  constructor
  · intro h
    constructor
    · exact fun x hx => (g.comp_node d G x).mp
        (h _ ((g.comp_node d F x).mpr hx))
    · intro e _ keep he
      have tagged := h (marker e) (Or.inr ⟨e,rfl,keep,he⟩)
      exact ((g.comp_marker d G e).mp tagged).1
  · rintro ⟨vertices,edges⟩ _ (⟨x,rfl,hx⟩ | ⟨e,rfl,keep,he⟩)
    · exact Or.inl ⟨x,rfl,vertices x hx⟩
    · exact Or.inr ⟨e,rfl,(fun hem => edges e (hG hem) keep he hem),vertices _ he⟩

theorem Reach.trans {F : List Nat} {x y z : Nat}
    (a : g.Reach F x y) (b : g.Reach F y z) : g.Reach F x z := by
  induction b with
  | root => exact a
  | forward listed kept _ ih => exact .forward listed kept ih
  | backward listed kept _ ih => exact .backward listed kept ih

theorem Reach.symm {F : List Nat} {x y : Nat}
    (a : g.Reach F x y) : g.Reach F y x := by
  induction a with
  | root => exact .root
  | forward listed kept _ ih => exact (Reach.backward listed kept .root).trans ih
  | backward listed kept _ ih => exact (Reach.forward listed kept .root).trans ih

/-- The witness required for a separation is equivalent to physical
disconnection as long as the source has a direction of its own. -/
theorem separated_iff (g : Diagram) (μ : Law Ω) (v : Nat → Ω → Nat)
    (F : List Nat) (i : Nat) (origin : ∃ d, g.sender d = g.src i) :
    (g.data μ v).Separated F i ↔ ¬g.Reach F (g.src i) (g.dst i) := by
  change (∃ d, ¬(g.comp d F (node (g.src i)) ↔ g.comp d F (node (g.dst i)))) ↔ _
  constructor
  · rintro ⟨d,bad⟩ path
    rw [comp_node,comp_node] at bad
    exact bad ⟨(fun x => x.trans path), (fun y => y.trans path.symm)⟩
  · intro noPath
    obtain ⟨d,atSource⟩ := origin
    refine ⟨d,?_⟩
    rw [comp_node,comp_node,atSource]
    exact fun h => noPath (h.mp .root)

end Diagram

#print axioms Executes.q_eq_tape
#print axioms Diagram.component_inclusion
#print axioms Diagram.separated_iff
end PaperTools
