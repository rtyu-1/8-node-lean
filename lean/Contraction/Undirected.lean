import Contraction.Contraction

/-!
# Physical undirected links

Each physical edge owns two opposite directions and has one shared budget.
The edge list partitions the direction names, so separate parallel links
are allowed. The weight of an edge multiplies the joint entropy of its
two tapes. For the operational statement the two directional alphabet
costs are added before applying the capacity constraint.
-/
noncomputable section
namespace PaperTools

open NCC41.ZeroRecovery NCC41.Paper.Bound Pairing

/-- Orientation names distinguish edges even if their endpoints coincide
with the endpoints of another edge. -/
structure UndirectedLayout (g : Diagram) (edges : List (Link ℝ)) where
  forward : Link ℝ → ℕ
  backward : Link ℝ → ℕ
  directions : ∀ e ∈ edges, e.dirs = [forward e, backward e]
  reverse_src : ∀ e ∈ edges, g.sender (backward e) = g.receiver (forward e)
  reverse_dst : ∀ e ∈ edges, g.receiver (backward e) = g.sender (forward e)
  no_loop : ∀ e ∈ edges, g.sender (forward e) ≠ g.receiver (forward e)
  unique : g.arcs.Nodup
  cover : (edges.flatMap Link.dirs).Perm g.arcs
  prices : ∀ e ∈ edges, 0 ≤ e.price

namespace UndirectedLayout

variable {base g : Diagram} {edges : List (Link ℝ)} {ops : List Op}
    {Ω : Type} [Fintype Ω] {μ : Law Ω} {v : ℕ → Ω → ℕ}

theorem opposite (u : UndirectedLayout base edges) {e : Link ℝ} (he : e ∈ edges) :
    u.forward e ≠ u.backward e := by
  intro same
  exact u.no_loop e he ((congrArg base.sender same).trans (u.reverse_src e he))

theorem partition (u : UndirectedLayout base edges) :
    (edges.flatMap Link.dirs).Nodup :=
  u.cover.symm.nodup u.unique

private theorem owner_unique (es : List (Link ℝ)) (nd : (es.flatMap Link.dirs).Nodup)
    {e f : Link ℝ} {d : ℕ} (he : e ∈ es) (hf : f ∈ es)
    (de : d ∈ e.dirs) (df : d ∈ f.dirs) : e = f := by
  induction es with
  | nil => simp at he
  | cons a es ih =>
    rw [List.flatMap_cons,List.nodup_append] at nd
    rcases List.mem_cons.mp he with rfl | tailE <;>
      rcases List.mem_cons.mp hf with rfl | tailF
    · rfl
    · exact (nd.2.2 d de d (List.mem_flatMap.mpr ⟨f,tailF,df⟩) rfl).elim
    · exact (nd.2.2 d df d (List.mem_flatMap.mpr ⟨e,tailE,de⟩) rfl).elim
    · exact ih nd.2.1 tailE tailF

/-- A direction cannot consume the capacity of two different physical edges. -/
theorem one_link (u : UndirectedLayout base edges) {d : ℕ} (h : d ∈ base.arcs) :
    ∃! e : Link ℝ, e ∈ edges ∧ d ∈ e.dirs := by
  obtain ⟨e,he,de⟩ := List.mem_flatMap.mp (u.cover.mem_iff.mpr h)
  exact ⟨e,⟨he,de⟩,fun _ hf => owner_unique edges u.partition hf.1 he hf.2 de⟩

/-- Every scheduled send uses one of the two orientations of a listed
physical link, with the corresponding distinct endpoints. -/
theorem endpoints (u : UndirectedLayout base edges) (sg : SameGraph base g)
    {t : ℕ} (ht : t < g.length) :
    ∃ e ∈ edges, (g.dir t = u.forward e ∨ g.dir t = u.backward e) ∧
      g.sender (g.dir t) ≠ g.receiver (g.dir t) := by
  have mem : g.dir t ∈ base.arcs := sg.arcs ▸ g.used t ht
  obtain ⟨e,he,hd⟩ := List.mem_flatMap.mp (u.cover.mem_iff.mpr mem)
  rw [u.directions e he, List.mem_cons, List.mem_singleton] at hd
  refine ⟨e,he,hd,?_⟩
  rw [sg.sender,sg.receiver]
  rcases hd with eq | eq
  · rw [eq]
    exact u.no_loop e he
  · rw [eq,u.reverse_src e he,u.reverse_dst e he]
    exact (u.no_loop e he).symm

private theorem tape_pair (g : Diagram) (a b : ℕ) (ne : a ≠ b) (ts : List ℕ) :
    g.tape [a,b] ts = join (g.tape [a] ts) (g.tape [b] ts) := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    by_cases ha : g.dir t = a
    · simp [Diagram.tape,ha,ne,ih]
      exact join_swap _ _ _
    by_cases hb : g.dir t = b
    · simp [Diagram.tape,hb,ne.symm,ih,join_assoc]
    · simp [Diagram.tape,ha,hb,ih]

/-- Two directional tapes are a single joint observation, even when
a payload is used in both orientations. -/
theorem joint_tape (u : UndirectedLayout base edges) (g : Diagram)
    {e : Link ℝ} (he : e ∈ edges) (ts : List ℕ) :
    g.tape e.dirs ts =
      join (g.tape [u.forward e] ts) (g.tape [u.backward e] ts) := by
  rw [u.directions e he]
  exact tape_pair g _ _ (u.opposite he) ts

/-- Finite zero-error cost on an undirected multigraph. -/
theorem entropy_bound (u : UndirectedLayout g edges)
    (plan : Construction g edges ops) (run : Executes g μ v) :
    bill g.ids (beta ops) (fun i => ent μ v (g.value i)) ≤
      (edges.map fun e => e.price * ent μ v
        (join (g.tape [u.forward e] g.events) (g.tape [u.backward e] g.events))).sum := by
  apply (PaperTools.contraction plan run).trans_eq
  apply congrArg List.sum
  apply List.map_congr_left
  intro e he
  rw [u.joint_tape g he]

variable (A : ℕ → Type) [∀ t, Fintype (A t)]

/-- A physical edge has one bill, adding all sends in each orientation. -/
def edgeBits (u : UndirectedLayout base edges) (g : Diagram) (e : Link ℝ) : ℝ :=
  totalBits g A [u.forward e] g.events + totalBits g A [u.backward e] g.events

private theorem bits_split (g : Diagram) (ds fs ts : List ℕ)
    (disjoint : ∀ d ∈ ds, d ∉ fs) :
    totalBits g A (ds ++ fs) ts = totalBits g A ds ts + totalBits g A fs ts := by
  induction ts with
  | nil => simp [totalBits]
  | cons t ts ih =>
    have term :
        (if g.dir t ∈ ds ++ fs then sendCost A t else 0) =
          (if g.dir t ∈ ds then sendCost A t else 0) +
          (if g.dir t ∈ fs then sendCost A t else 0) := by
      by_cases hd : g.dir t ∈ ds
      · simp [hd,disjoint _ hd]
      · simp [hd]
    simp only [totalBits,List.map_cons,List.sum_cons] at ih ⊢
    rw [term,ih,add_add_add_comm]

theorem edgeBits_eq (u : UndirectedLayout base edges) (g : Diagram)
    {e : Link ℝ} (he : e ∈ edges) :
    u.edgeBits A g e = totalBits g A e.dirs g.events := by
  rw [edgeBits,u.directions e he]
  exact (bits_split A g [u.forward e] [u.backward e] g.events
    (by simpa using u.opposite he)).symm

private theorem sum_by_group (g : Diagram) (es : List (Link ℝ))
    (nd : (es.flatMap Link.dirs).Nodup) :
    (es.map fun e => totalBits g A e.dirs g.events).sum =
      totalBits g A (es.flatMap Link.dirs) g.events := by
  induction es with
  | nil =>
    simp [totalBits]
  | cons e es ih =>
    rw [List.flatMap_cons,List.nodup_append] at nd
    rw [List.map_cons,List.sum_cons,List.flatMap_cons,ih nd.2.1,
      bits_split A _ _ _ _ (fun d hd h => nd.2.2 d hd d h rfl)]

/-- Every transmission has been charged once across the whole network. -/
theorem total_bits (u : UndirectedLayout base edges) (sg : SameGraph base g) :
    (edges.map (u.edgeBits A g)).sum = (g.events.map (sendCost A)).sum := by
  have eq : edges.map (u.edgeBits A g) =
      edges.map (fun e => totalBits g A e.dirs g.events) :=
    List.map_congr_left (fun _ he => u.edgeBits_eq A g he)
  rw [eq,sum_by_group A g edges u.partition,totalBits]
  apply congrArg List.sum
  apply List.map_congr_left
  intro t ht
  have h : t < g.length := List.mem_range.mp (List.mem_reverse.mp ht)
  exact if_pos (u.cover.mem_iff.mpr (sg.arcs ▸ g.used t h))

/-- Operational closure written with separate send alphabets and a single
two-direction capacity inequality for each undirected edge. -/
def Rates (u : UndirectedLayout base edges) (c : Link ℝ → ℝ) (r : ℕ → ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ (g : Diagram) (Ω : Type) (inst : Fintype Ω)
      (μ : @Law Ω inst) (v : ℕ → Ω → ℕ) (N : ℕ)
      (alph : ℕ → Type) (size : ∀ t, Fintype (alph t)) (f : ∀ t, Ω → alph t),
    SameGraph base g ∧ @Executes Ω inst g μ v ∧ 0 < N ∧
    (∀ t < g.length, ∀ x y, f t x = f t y → agree v (g.payload t) x y) ∧
    (∀ e ∈ edges, @edgeBits base edges alph size u g e ≤ (N : ℝ) * c e) ∧
    ∀ i ∈ base.ids, (N : ℝ) * (r i - δ) ≤ @ent Ω inst μ v (g.value i)

variable {c : Link ℝ → ℝ} {r : ℕ → ℝ}

theorem rates_iff (u : UndirectedLayout base edges) :
    u.Rates c r ↔ BlockRates base edges c r := by
  constructor
  · intro h δ pos
    obtain ⟨g,W,inst,p,w,N,B,s,f,sg,run,n,fit,cap,near⟩ := h δ pos
    letI : ∀ t, Fintype (B t) := s
    refine ⟨g,W,inst,p,w,N,sg,run,n,⟨B,s,f,fit,?_⟩,near⟩
    intro e he
    exact (u.edgeBits_eq B g he).symm.trans_le (cap e he)
  · intro h δ pos
    obtain ⟨g,W,inst,p,w,N,sg,run,n,⟨B,s,f,fit,cap⟩,near⟩ := h δ pos
    letI : ∀ t, Fintype (B t) := s
    refine ⟨g,W,inst,p,w,N,B,s,f,sg,run,n,fit,?_,near⟩
    intro e he
    exact (u.edgeBits_eq B g he).trans_le (cap e he)

/-- Capacity inequality in physical edge units, one capacity per link. -/
theorem rate_bound (u : UndirectedLayout base edges)
    (plan : Construction base edges ops) (rates : ∀ i ∈ base.ids, 0 ≤ r i)
    (ach : u.Rates c r) :
    bill base.ids (beta ops) r ≤ (edges.map fun e => e.price * c e).sum :=
  contraction_block_rates plan u.prices rates (u.rates_iff.mp ach)

#print axioms one_link
#print axioms endpoints
#print axioms joint_tape
#print axioms entropy_bound
#print axioms total_bits
#print axioms rates_iff
#print axioms rate_bound

end UndirectedLayout
end PaperTools
