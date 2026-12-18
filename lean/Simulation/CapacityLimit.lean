import Contraction.Pairings
import Entropy.Alphabet
import Entropy.Protocol

/-!
# From a fixed construction to the operational rate inequality

The matching and its nonnegative-score variant depend only on the graph.
The schedule, alphabets, probability space, and number of transmissions can
all vary with the approximating protocol. No assumption bounds the entropy
of a transcript: the bound follows from the cardinality of its alphabet.
-/
noncomputable section
namespace PaperTools.Pairing

open NCC41.Paper NCC41.Paper.Bound NCC41.Paper.Constructive

structure SameGraph (base g : Diagram) : Prop where
  ids : g.ids = base.ids
  arcs : g.arcs = base.arcs
  src : g.src = base.src
  dst : g.dst = base.dst
  sender : g.sender = base.sender
  receiver : g.receiver = base.receiver

variable {base g : Diagram}

theorem SameGraph.symm (s : SameGraph base g) : SameGraph g base :=
  ⟨s.ids.symm,s.arcs.symm,s.src.symm,s.dst.symm,s.sender.symm,s.receiver.symm⟩

theorem SameGraph.reach (s : SameGraph base g) {F : List ℕ} {x y : ℕ}
    (r : base.Reach F x y) : g.Reach F x y := by
  induction r with
  | root => exact .root
  | @forward e mem out _ ih =>
    rw [← s.receiver]
    exact .forward (by rw [s.arcs]; exact mem) out (by rw [s.sender]; exact ih)
  | @backward e mem out _ ih =>
    rw [← s.sender]
    exact .backward (by rw [s.arcs]; exact mem) out (by rw [s.receiver]; exact ih)

theorem SameGraph.comp (s : SameGraph base g) : g.comp = base.comp := by
  funext d F y
  have h : ∀ a b, g.Reach F a b ↔ base.Reach F a b :=
    fun _ _ => ⟨s.symm.reach,s.reach⟩
  simp only [Diagram.comp, s.sender, h]

/-- A projection retaining precisely the fields used to check a construction.
No validity of a fictitious protocol is asserted. -/
def frame (base : Diagram) : Data ℝ :=
  base.data (uniform Unit) (fun _ _ => 0)

structure SameFrame (p q : Data ℝ) : Prop where
  ids : q.ids = p.ids
  src : q.src = p.src
  dst : q.dst = p.dst
  sender : q.sender = p.sender
  receiver : q.receiver = p.receiver
  comp : q.comp = p.comp

theorem SameGraph.data (s : SameGraph base g) {Ω : Type} [Fintype Ω]
    (μ : Law Ω) (v : ℕ → Ω → ℕ) : SameFrame (frame base) (g.data μ v) := by
  constructor
  · exact s.ids
  · simp only [frame,Diagram.data,s.src]
  · simp only [frame,Diagram.data,s.dst]
  · simp only [frame,Diagram.data,s.sender]
  · simp only [frame,Diagram.data,Diagram.target,s.arcs,s.sender,s.receiver]
  · exact s.comp

variable {p q : Data ℝ} {edges : List (Link ℝ)} {ops : List Op} {op : Op}

theorem SameFrame.permitted (s : SameFrame p q) (h : Permitted p op) : Permitted q op := by
  cases op <;>
    simpa only [Permitted, Data.Separated, s.ids,s.comp,s.src,s.dst] using h

theorem SameFrame.pairs (s : SameFrame p q) (m : Matching p edges ops) :
    Nonempty (Matching q edges ops) := by
  have ie : inputs q = inputs p := by
    funext op
    cases op <;> simp only [inputs,s.receiver]
  have oe : outputs q = outputs p := by
    funext op
    cases op <;> simp only [outputs,s.sender]
  unfold Matching supplies demands
  rw [ie,oe]
  refine ⟨⟨m.weight,m.nonneg,m.row,m.col,?_,?_⟩⟩
  · intro i j pos
    simpa only [Compatible,s.comp,s.ids,s.src] using m.support i j pos
  · intro j gap
    simpa only [Free,s.comp,s.ids,s.src] using m.slack j gap

/-- Reveal a negatively scoring session at every position. -/
def mark (b : ℕ → ℝ) (K : Bits) : Bits :=
  fun i => if b i < 0 then true else K i

def liftOp (b : ℕ → ℝ) : Op → Op
  | .contract w a K L => .contract w a (mark b K) (mark b L)
  | .separate w F K L => .separate w F (mark b K) (mark b L)

def positive (ops : List Op) := ops.map (liftOp (beta ops))

private theorem changed {b : ℕ → ℝ} {K L : Bits} {i : ℕ}
    (h : mark b K i ≠ mark b L i) : K i ≠ L i := by
  intro eq
  apply h
  simp only [mark,eq]

theorem lift_permitted (b : ℕ → ℝ) (h : Permitted p op) : Permitted p (liftOp b op) := by
  cases op with
  | separate w F K L =>
    exact ⟨h.1,h.2.1,fun i hi ne => h.2.2 i hi (changed ne)⟩
  | contract w a K L =>
    obtain ⟨w0,c0,a0,mon,across⟩ := h
    refine ⟨w0,c0,a0,?_,fun i hi ne => across i hi (changed ne)⟩
    intro i hi
    unfold mark
    by_cases neg : b i < 0
    · simp only [if_pos neg,imp_self]
    · simp only [if_neg neg]
      exact mon i hi

private theorem beta_lift (b : ℕ → ℝ) (ops : List Op) (i : ℕ) :
    beta (ops.map (liftOp b)) i = if b i < 0 then 0 else beta ops i := by
  induction ops with
  | nil => simp [beta]
  | cons op ops ih =>
    cases op <;> by_cases neg : b i < 0 <;>
      simp [beta,ih,liftOp,score,changeBy,flag,mark,neg]

theorem beta_positive (ops : List Op) :
    beta (positive ops) = fun i => max (beta ops i) 0 := by
  funext i
  unfold positive
  rw [beta_lift]
  split
  · exact (max_eq_right (by exact le_of_lt (by assumption))).symm
  · exact (max_eq_left (le_of_not_gt (by assumption))).symm

/-- Supply ports originating on the physical links keep the initial off mask.
Other supply ports update just like demand ports. -/
private def Raised (b : ℕ → ℝ) (supply : Bool) (x y : Port) : Prop :=
  x.d = y.d ∧ x.F = y.F ∧ x.weight = y.weight ∧
    (y.K = mark b x.K ∨ (supply = true ∧ y.K = x.K))

private theorem raised_append {b : ℕ → ℝ} {s : Bool} {xs ys xs' ys' : List Port}
    (h : List.Forall₂ (Raised b s) xs ys) (h' : List.Forall₂ (Raised b s) xs' ys') :
    List.Forall₂ (Raised b s) (xs ++ xs') (ys ++ ys') := by
  induction h with
  | nil => exact h'
  | cons h _ ih => exact .cons h ih

private theorem raised_group (b : ℕ → ℝ) (s : Bool) (w : ℝ) (F : List ℕ) (K : Bits) :
    List.Forall₂ (Raised b s) (group w F K) (group w F (mark b K)) := by
  unfold group
  generalize F = G at *
  suffices aux : ∀ ds : List ℕ, List.Forall₂ (Raised b s)
      (ds.map fun d => ⟨d,G,K,w⟩) (ds.map fun d => ⟨d,G,mark b K,w⟩) from aux G
  intro ds
  induction ds with
  | nil => exact .nil
  | cons d ds ih => exact .cons ⟨rfl,rfl,rfl,.inl rfl⟩ ih

private theorem raised_child (b : ℕ → ℝ) (s : Bool) (w : ℝ)
    (a : Child ℝ) (v : ℕ → ℕ) (K : Bits) :
    List.Forall₂ (Raised b s) (childPorts w a v K) (childPorts w a v (mark b K)) := by
  unfold childPorts
  induction a.dirs with
  | nil => exact .nil
  | cons d ds ih => exact .cons ⟨rfl,rfl,rfl,.inl rfl⟩ ih

private theorem raised_demands (p : Data ℝ) (b : ℕ → ℝ) (ops : List Op) :
    List.Forall₂ (Raised b false) (demands p ops) (demands p (ops.map (liftOp b))) := by
  unfold demands
  induction ops with
  | nil => exact .nil
  | cons op ops ih =>
    rw [List.map_cons,List.flatMap_cons,List.flatMap_cons]
    apply raised_append _ ih
    cases op with
    | contract w a K L => exact raised_child b false w a p.receiver K
    | separate w F K L => exact raised_group b false w F K

private theorem raised_supplies (p : Data ℝ) (b : ℕ → ℝ) (edges : List (Link ℝ)) (ops : List Op) :
    List.Forall₂ (Raised b true) (supplies p edges ops) (supplies p edges (ops.map (liftOp b))) := by
  unfold supplies
  apply raised_append
  · induction rootPorts edges with
    | nil => exact .nil
    | cons _ _ ih => exact .cons ⟨rfl,rfl,rfl,.inr ⟨rfl,rfl⟩⟩ ih
  · induction ops with
    | nil => exact .nil
    | cons op ops ih =>
      rw [List.map_cons,List.flatMap_cons,List.flatMap_cons]
      apply raised_append _ ih
      cases op with
      | contract w a K L => exact raised_child b true w a p.sender L
      | separate w F K L => exact raised_group b true w F L

private theorem raised_compatible {b : ℕ → ℝ} {x x' y y' : Port}
    (hx : Raised b true x x') (hy : Raised b false y y') (h : Compatible p x y) :
    Compatible p x' y' := by
  obtain ⟨dx,fx,_,kx⟩ := hx
  obtain ⟨dy,fy,_,ky⟩ := hy
  have ky' : y'.K = mark b y.K := ky.resolve_right (by simp)
  unfold Compatible
  rw [← dx,← dy,← fx,← fy,ky']
  refine ⟨h.1,h.2.1,?_⟩
  intro i hi inside k
  by_cases neg : b i < 0
  · exact if_pos neg
  · apply (if_neg neg).trans
    apply h.2.2 i hi inside
    rcases kx with eq | ⟨_,eq⟩
    · simpa only [eq,mark,if_neg neg] using k
    · rwa [← eq]

private theorem raised_free {b : ℕ → ℝ} {y y' : Port}
    (hy : Raised b false y y') (h : Free p y) : Free p y' := by
  obtain ⟨dy,fy,_,ky⟩ := hy
  have ky' : y'.K = mark b y.K := ky.resolve_right (by simp)
  unfold Free
  rw [← dy,← fy,ky']
  intro i hi inside
  simp only [mark, h i hi inside, ite_self]

private theorem raised_matrix {b : ℕ → ℝ} {xs xs' ys ys' : List Port}
    (hx : List.Forall₂ (Raised b true) xs xs')
    (hy : List.Forall₂ (Raised b false) ys ys')
    (m : Matrix p xs ys) : Nonempty (Matrix p xs' ys') := by
  let u := finCongr hx.length_eq.symm
  let v := finCongr hy.length_eq.symm
  have rx : ∀ i, Raised b true (xs.get (u i)) (xs'.get i) := fun i => hx.get _ _
  have ry : ∀ j, Raised b false (ys.get (v j)) (ys'.get j) := fun j => hy.get _ _
  refine ⟨⟨fun i j => m.weight (u i) (v j),fun i j => m.nonneg _ _,?_,?_,?_,?_⟩⟩
  · intro i
    rw [v.sum_comp (m.weight (u i)), ← (rx i).2.2.1]
    exact m.row (u i)
  · intro j
    rw [u.sum_comp (fun i => m.weight i (v j)), ← (ry j).2.2.1]
    exact m.col (v j)
  · intro i j pos
    exact raised_compatible (rx i) (ry j) (m.support _ _ pos)
  · intro j gap
    rw [u.sum_comp (fun i => m.weight i (v j)), ← (ry j).2.2.1] at gap
    exact raised_free (ry j) (m.slack _ gap)

theorem positive_pairs (m : Matching p edges ops) : Nonempty (Matching p edges (positive ops)) :=
  raised_matrix (raised_supplies p _ edges ops) (raised_demands p _ ops) m

theorem positive_cost (run : p.Schedule)
    (legal : ∀ op ∈ ops, Permitted p op)
    (localBounds : ∀ op ∈ ops, LocalBound p (liftOp (beta ops) op))
    (pairs : Matching p edges ops) :
    bill p.ids (fun i => max (beta ops i) 0) p.r ≤ edgeTotal p edges := by
  rw [← beta_positive]
  obtain ⟨m⟩ := positive_pairs pairs
  apply combine run _ _ m
  · intro op ho
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp ho
    exact lift_permitted _ (legal a ha)
  · intro op ho
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp ho
    exact localBounds a ha


/-- A bound for all finite executions, irrespective of the alphabets. -/
def BoundOn (base : Diagram) (edges : List (Link ℝ)) (b : ℕ → ℝ) : Prop :=
  ∀ (g : Diagram), SameGraph base g → ∀ (Ω : Type) [Fintype Ω]
    (μ : Law Ω) (v : ℕ → Ω → ℕ), Executes g μ v →
      bill g.ids b (g.data μ v).r ≤ edgeTotal (g.data μ v) edges

/-- Physical alphabet accounting for an N-use execution. For each undirected
link one encoding carries the entire joint transcript in both directions.
The alphabet can be the product of all the link's transmission alphabets.
Allowing a smaller alphabet only strengthens the conclusion. -/
def FitsAlphabet {Ω : Type} (g : Diagram) (v : ℕ → Ω → ℕ)
    (edges : List (Link ℝ)) (c : Link ℝ → ℝ) (N : ℕ) : Prop :=
  ∀ e ∈ edges, ∃ (A : Type) (inst : Fintype A) (f : Ω → A),
    (∀ x y, f x = f y → agree v (g.tape e.dirs g.events) x y) ∧
      Real.log (@Fintype.card A inst) / Real.log 2 ≤ (N : ℝ) * c e

/-- Downward closure and limits of finite block rates. This also permits
nonuniform independent inputs, hence includes the uniform-message model. -/
def Achievable (base : Diagram) (edges : List (Link ℝ)) (c : Link ℝ → ℝ)
    (t : ℕ → ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ (g : Diagram) (Ω : Type) (inst : Fintype Ω) (μ : @Law Ω inst)
      (v : ℕ → Ω → ℕ) (N : ℕ),
    SameGraph base g ∧ @Executes Ω inst g μ v ∧ 0 < N ∧ FitsAlphabet g v edges c N ∧
    ∀ i ∈ base.ids, t i ≤ (@Diagram.data Ω inst g μ v).r i / (N : ℝ) + δ

variable {c : Link ℝ → ℝ} {t b : ℕ → ℝ}

theorem alphabet_cost {Ω : Type} [Fintype Ω] {μ : Law Ω} {v : ℕ → Ω → ℕ} {N : ℕ}
    (prices : ∀ e ∈ edges, 0 ≤ e.price) (fit : FitsAlphabet g v edges c N) :
    edgeTotal (g.data μ v) edges ≤ (N : ℝ) * capacityCost edges c := by
  induction edges with
  | nil => simp [edgeTotal, capacityCost]
  | cons e es ih =>
    have tail := ih (fun a ha => prices a (List.mem_cons_of_mem _ ha))
      (fun a ha => fit a (List.mem_cons_of_mem _ ha))
    obtain ⟨A,inst,f,dec,cost⟩ := fit e List.mem_cons_self
    letI : Fintype A := inst
    have h : (g.data μ v).H ((g.data μ v).tape e.dirs) ≤ (N : ℝ) * c e :=
      (H_le_card μ (agree_equiv v _) f dec).trans cost
    change e.price * (g.data μ v).H ((g.data μ v).tape e.dirs) +
      edgeTotal (g.data μ v) es ≤ (N : ℝ) * (e.price * c e + capacityCost es c)
    rw [mul_add,mul_left_comm (N : ℝ) e.price]
    exact add_le_add (mul_le_mul_of_nonneg_left h (prices e List.mem_cons_self)) tail

private theorem bill_mono (I : List ℕ) (b t r : ℕ → ℝ)
    (h : ∀ i ∈ I, b i * t i ≤ b i * r i) :
    bill I b t ≤ bill I b r := by
  induction I with
  | nil => exact le_rfl
  | cons i I ih =>
    exact add_le_add (h i List.mem_cons_self)
      (ih (fun j hj => h j (List.mem_cons_of_mem _ hj)))

private theorem scale_bill (I : List ℕ) (b r : ℕ → ℝ) (n δ : ℝ) :
    bill I b (fun i => r i / n + δ) = bill I b r / n + (I.map b).sum * δ := by
  induction I with
  | nil => simp [bill]
  | cons i I ih =>
    change b i * (r i / n + δ) + bill I b (fun i => r i / n + δ) =
      (b i * r i + bill I b r) / n + (b i + (I.map b).sum) * δ
    rw [ih]
    ring

private theorem closure_nonneg (prices : ∀ e ∈ edges, 0 ≤ e.price)
    (pos : ∀ i, 0 ≤ b i) (finite : BoundOn base edges b)
    (closure : Achievable base edges c t) :
    bill base.ids b t ≤ capacityCost edges c := by
  have bound : ∀ δ : ℝ, 0 < δ →
      bill base.ids b t ≤ capacityCost edges c + (base.ids.map b).sum * δ := by
    intro δ hδ
    obtain ⟨g,Ω,inst,μ,v,N,s,run,n,fit,near⟩ := closure δ hδ
    letI : Fintype Ω := inst
    have h := finite g s Ω μ v run
    rw [s.ids] at h
    have hN : (0 : ℝ) < (N : ℝ) := by exact_mod_cast n
    have hcost : bill base.ids b (g.data μ v).r / (N : ℝ) ≤ capacityCost edges c := by
      apply (div_le_iff₀ hN).mpr
      rw [mul_comm]
      exact h.trans (alphabet_cost prices fit)
    apply le_trans (bill_mono base.ids b t (fun i => (g.data μ v).r i / (N : ℝ) + δ)
      (fun i hi => mul_le_mul_of_nonneg_left (near i hi) (pos i)))
    rw [scale_bill]
    exact add_le_add_right hcost _
  by_contra! h
  let E := bill base.ids b t - capacityCost edges c
  have hE : 0 < E := sub_pos.mpr h
  let B := (base.ids.map b).sum
  have hB : 0 < B + 1 := by
    have aux : 0 ≤ B := List.sum_nonneg (by
      intro x hx
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
      exact pos i)
    exact add_pos_of_nonneg_of_pos aux zero_lt_one
  have small := div_pos hE hB
  have wt := mul_div_cancel₀ E hB.ne'
  have bound' := bound _ small
  unfold E B at *
  linarith only [wt,bound',small]

/-- Close a finite positive-part estimate for arbitrary target rates. -/
theorem rate (prices : ∀ e ∈ edges, 0 ≤ e.price)
    (nonneg : ∀ i ∈ base.ids, 0 ≤ t i)
    (finite : BoundOn base edges (fun i => max (b i) 0))
    (closure : Achievable base edges c t) :
    bill base.ids b t ≤ capacityCost edges c := by
  apply le_trans _ (closure_nonneg prices (fun i => le_max_right (b i) 0) finite closure)
  generalize base.ids = I at *
  clear closure finite
  induction I with
  | nil => exact le_rfl
  | cons i I ih =>
    exact add_le_add (mul_le_mul_of_nonneg_right (le_max_left (b i) 0)
      (nonneg i List.mem_cons_self))
      (ih fun j hj => nonneg j (List.mem_cons_of_mem _ hj))

/-- Use the very same matching for every finite code. The remaining local
work concerns only the contraction operations on their selected messages. -/
theorem positive_bound (legal : ∀ op ∈ ops, Permitted (frame base) op)
    (pairs : Matching (frame base) edges ops)
    (children : ∀ (g : Diagram), SameGraph base g → ∀ (Ω : Type) [Fintype Ω]
      (μ : Law Ω) (v : ℕ → Ω → ℕ), Executes g μ v →
      ∀ op ∈ ops, LocalBound (g.data μ v) (liftOp (beta ops) op)) :
    BoundOn base edges (fun i => max (beta ops i) 0) := by
  intro g s Ω _ μ v run
  obtain ⟨m⟩ := (s.data μ v).pairs pairs
  exact positive_cost run.schedule (fun op ho => (s.data μ v).permitted (legal op ho))
    (children g s Ω μ v run) m

#print axioms positive_cost
#print axioms positive_bound
#print axioms rate
end PaperTools.Pairing
