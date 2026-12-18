import Routing.FlowSources

/-!
# From individual forwarding walks to the aggregate network

One logical transmission follows one finite list of physical hops. The
edge name distinguishes parallel edges, and the direction bit records
the orientation. A hop does not branch or change the symbol. Each use
of an edge, including a repeated use of the same edge, incurs the full
alphabet charge. We build a simultaneous flow directly by subtracting
backwards from forwards traversals. Cancellation on a walk can only
decrease the load assigned to that transmission.
-/

noncomputable section
open scoped Classical
open Finset
namespace PaperTools.Flow.Physical
open Pairing Merger

variable {V E I : Type}

/-- The direction true goes from a to b. No simplicity condition on the
walk is needed. -/
inductive Walk (a b : E → V) : V → V → List (E × Bool) → Prop
  | stay (u : V) : Walk a b u u []
  | forward (e : E) {v : V} {tail : List (E × Bool)} :
      Walk a b (b e) v tail → Walk a b (a e) v ((e,true) :: tail)
  | backward (e : E) {v : V} {tail : List (E × Bool)} :
      Walk a b (a e) v tail → Walk a b (b e) v ((e,false) :: tail)

/-- The same cost is paid at every hop regardless of direction. -/
def charge (x : ℝ) (e : E) : List (E × Bool) → ℝ
  | [] => 0
  | (f,_) :: tail => (if f = e then x else 0) + charge x e tail

def signed (x : ℝ) (e : E) : List (E × Bool) → ℝ
  | [] => 0
  | (f,rev) :: tail =>
    (if f = e then (if rev then x else -x) else 0) + signed x e tail

theorem abs_signed {x : ℝ} (hx : 0 ≤ x) (e : E) (path : List (E × Bool)) :
    |signed x e path| ≤ charge x e path := by
  induction path with
  | nil => simp [signed,charge]
  | cons head tail ih =>
    obtain ⟨f,r⟩ := head
    rw [signed,charge]
    apply (abs_add_le _ _).trans
    apply add_le_add _ ih
    by_cases he : f = e <;> cases r <;> simp [he,abs_of_nonneg hx]

variable {a b : E → V} {u v : V} {path : List (E × Bool)}

/-- Net supply along a walk telescopes exactly. Every intermediate
vertex receives and forwards the same amount. -/
theorem Walk.net [Fintype E] (h : Walk a b u v path) (i : I) (x : ℝ) :
    (∑ e, signed x e path • (point i (a e) - point i (b e))) =
      x • (point i u - point i v) := by
  induction h with
  | stay => simp [signed]
  | forward e rest ih =>
    simp only [signed,if_true,add_smul,sum_add_distrib,ih]
    simp only [ite_smul,zero_smul,sum_ite_eq,mem_univ,if_true]
    rw [← smul_add,sub_add_sub_cancel]
  | backward e rest ih =>
    simp only [signed,Bool.false_eq_true,if_false,add_smul,sum_add_distrib,ih]
    simp only [ite_smul,zero_smul,sum_ite_eq,mem_univ,if_true]
    rw [neg_smul,← smul_neg,neg_sub,← smul_add,sub_add_sub_cancel]

/-- A whole family of walks gives one flow with one commodity per send.
The hypothesis charges both directions before cancellation. -/
theorem simultaneous [Fintype E] [Fintype I] {s t : I → V} {x : I → ℝ} {c : E → ℝ}
    (paths : I → List (E × Bool)) (walks : ∀ i, Walk a b (s i) (t i) (paths i))
    (nn : ∀ i, 0 ≤ x i)
    (load : ∀ e, (∑ i, charge (x i) e (paths i)) ≤ c e) :
    Routes s t a b x c := by
  refine ⟨fun e i => signed (x i) e (paths i),?_,?_⟩
  · intro e
    exact (sum_le_sum (fun i _ => abs_signed (nn i) e (paths i))).trans (load e)
  · unfold Flow.net supply
    rw [sum_comm]
    exact sum_congr rfl fun i _ => (walks i).net i (x i)

variable {φ : ℕ → V} {g base : Diagram} {c : E → ℝ} {N : ℕ} {A : ℕ → Type}
    {walks : ℕ → List (E × Bool)} {S : Finset ℕ} {r : ℕ → ℝ}

/-- A routing instruction for each occurrence of a symbol. The load
uses the original list of transmission times and both orientations. -/
structure Plan (φ : ℕ → V) (g : Diagram) (a b : E → V) (c : E → ℝ)
    (N : ℕ) (A : ℕ → Type) [∀ t, Fintype (A t)] (walks : ℕ → List (E × Bool)) : Prop where
  follows : ∀ t < g.length, Walk a b (φ (g.sender (g.dir t))) (φ (g.receiver (g.dir t))) (walks t)
  shared : ∀ e, (g.events.map fun t => charge (sendCost A t) e (walks t)).sum ≤ (N : ℝ) * c e

theorem alphabet_nonneg [∀ t, Fintype (A t)] (t : ℕ) : 0 ≤ sendCost A t := by
  apply div_nonneg _ (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le
  rcases Nat.eq_zero_or_pos (Fintype.card (A t)) with h | h
  · simp [h]
  · exact Real.log_nonneg (by exact_mod_cast h)

theorem Plan.forwarded [Fintype E] [∀ t, Fintype (A t)]
    (fit : Plan φ g a b c N A walks) : Forwarded φ g a b c N A := by
  unfold Forwarded
  apply simultaneous (I := ↥g.events.toFinset) (fun t => walks t)
  · intro t
    exact fit.follows t (List.mem_range.mp (List.mem_reverse.mp (List.mem_toFinset.mp t.property)))
  · exact fun t => alphabet_nonneg t
  · intro e
    rw [list_sum g.events (events_nodup g) (fun t => charge (sendCost A t) e (walks t))]
    exact fit.shared e

/-- All source assignments, with one independent choice per session.
A size of one is allowed for an unused session. -/
abbrev Inputs (g : Diagram) (D : ℕ → ℕ) := (i : g.ids.toFinset) → Fin (D i)

/-- Only the incidence and chronology fields of g are used. A letter
is sent once and relayed unchanged along its associated walk. Encoding
and decoding must work pointwise for *every* pair of input tuples. -/
structure Protocol (g : Diagram) (D L : ℕ → ℕ) (letter : ∀ t, Inputs g D → Fin (L t)) : Prop where
  send : ∀ t < g.length, ∀ x y,
    (∀ i : g.ids.toFinset, g.src i = g.sender (g.dir t) → x i = y i) →
    (∀ j < t, g.receiver (g.dir j) = g.sender (g.dir t) → letter j x = letter j y) →
    letter t x = letter t y
  read : ∀ i : g.ids.toFinset, ∀ x y,
    (∀ k : g.ids.toFinset, g.src k = g.dst i → x k = y k) →
    (∀ j < g.length, g.receiver (g.dir j) = g.dst i → letter j x = letter j y) →
    x i = y i

/-- The physical rate region, expressed using only alphabets, source and
wire letters, incidence, chronological dependence and walk capacities.
Neither entropy inequalities nor the existence of an aggregate flow
are part of the definition. -/
def Achievable (S : Finset ℕ) (φ : ℕ → V) (base : Diagram) (a b : E → V)
    (r : ℕ → ℝ) (c : E → ℝ) : Prop :=
  Placement S φ base ∧ ∀ δ : ℝ, 0 < δ →
    ∃ (g : Diagram) (N : ℕ) (D L : ℕ → ℕ)
      (letter : ∀ t, Inputs g D → Fin (L t)) (paths : ℕ → List (E × Bool)),
    g.ids = base.ids ∧ g.src = base.src ∧ g.dst = base.dst ∧
    Located g S ∧ 0 < N ∧ (∀ i, 0 < D i) ∧ Protocol g D L letter ∧
    Plan φ g a b c N (fun t => Fin (L t)) paths ∧
    ∀ i ∈ g.ids, (N : ℝ) * (r i - δ) ≤ Real.log (D i) / Real.log 2

namespace Protocol

variable {D L : ℕ → ℕ} (letter : ∀ t, Inputs g D → Fin (L t))

/-- Separate even and odd observation slots ensure that no old mask
or auxiliary randomness enters the interpretation. -/
def diagram (g : Diagram) : Diagram :=
  {g with value := fun i => slot (2*i), payload := fun t => slot (2*t+1)}

def sourceValue (j : ℕ) (x : Inputs g D) : ℕ :=
  if h : j ∈ g.ids.toFinset then (x ⟨j,h⟩).val else 0

def wireValue (j : ℕ) (x : Inputs g D) : ℕ := (letter j x).val

def observed (k : ℕ) (x : Inputs g D) : ℕ :=
  if k % 2 = 0 then
    sourceValue (k/2) x
  else wireValue letter (k/2) x

theorem represents : Represents (diagram g) (fun i => Fin (D i)) (observed letter) := by
  intro i x y
  change agree (observed letter) (slot (2*i.val)) x y ↔ x i = y i
  rw [agree_slot]
  have mem : i.val ∈ g.ids.toFinset := i.property
  simp only [observed,show 2*i.val % 2 = 0 by omega,if_true,
    show 2*i.val / 2 = i.val by omega]
  simp only [sourceValue,dif_pos mem,Fin.val_inj]
  rfl

theorem wire (t : ℕ) (x y : Inputs g D) :
    agree (observed letter) ((diagram g).payload t) x y ↔ letter t x = letter t y := by
  change agree (observed letter) (slot (2*t+1)) x y ↔ _
  rw [agree_slot]
  simp only [observed,if_neg (show (2*t+1)%2 ≠ 0 by omega),
    show (2*t+1)/2=t by omega]
  simp only [wireValue,Fin.val_inj]

variable [∀ i, Nonempty (Fin (D i))]

theorem executes (run : Protocol g D L letter) :
    Executes (diagram g) (uniform _) (observed letter) where
  independent := sources_independent _ (represents letter)
  send := by
    intro t ht x y inputs recv
    apply (wire letter t x y).mpr
    apply run.send t ht
    · intro i eq
      exact (represents letter i x y).mp (inputs i (List.mem_toFinset.mp i.property) eq)
    · intro j hj eq
      exact (wire letter j x y).mp (recv j hj eq)
  decode := by
    intro i hi x y inputs recv
    let j : g.ids.toFinset := ⟨i,List.mem_toFinset.mpr hi⟩
    apply (represents letter j x y).mpr
    apply run.read
    · intro k eq
      exact (represents letter k x y).mp (inputs k (List.mem_toFinset.mp k.property) eq)
    · intro t ht eq
      exact (wire letter t x y).mp (recv t ht eq)

end Protocol

theorem Achievable.coded [Fintype E] (h : Achievable S φ base a b r c) :
    Coded S φ base a b r c := by
  refine ⟨h.1,?_⟩
  intro δ hδ
  obtain ⟨net,n,D,L,letter,paths,ids,src,dst,loc,pos,size,run,fit,near⟩ := h.2 δ hδ
  letI : ∀ i, Nonempty (Fin (D i)) := fun i => ⟨⟨0,size i⟩⟩
  refine ⟨Protocol.diagram net,Inputs net D,inferInstance,uniform _,Protocol.observed letter,
    n,fun t => Fin (L t),fun _ => inferInstance,letter,ids,src,dst,?_,
    Protocol.executes letter run,sources_uniform _ (Protocol.represents letter),pos,
    fun t _ x y => (Protocol.wire letter t x y).mpr,fit.forwarded,?_⟩
  · exact ⟨loc.ids,loc.arcs⟩
  · intro i hi
    apply le_trans _ (le_of_eq (source_entropy _ (Protocol.represents letter) i hi).symm)
    rw [Fintype.card_fin]
    exact near i hi

theorem Achievable.routed [Fintype E] [Fintype V] (h : Achievable S φ base a b r c)
    (est : Estimate S) (hr : ∀ i ∈ base.ids, 0 ≤ r i) (hc : ∀ e, 0 ≤ c e) :
    Routed φ base a b r c :=
  transfer est hr hc h.coded

#print axioms Plan.forwarded
#print axioms Protocol.executes
#print axioms Achievable.coded
#print axioms Achievable.routed
end PaperTools.Flow.Physical
