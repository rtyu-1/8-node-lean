import Metrics.PathLiftPrice
import Metrics.PacketIO

/-!
# Joint transcript cost on the original edges

Apply a principal extension *before* extending the sessions. Each receiver
already has the entire earlier transcript on the edge used for the current
send. Thus the increment in the joint edge entropy pays for a token from
which that receiver can reconstruct the send. The argument counts both
directions together and makes no freshness assumption on the original code.
-/

noncomputable section
open scoped Classical
namespace PaperTools.Net
open NCC41.ZeroRecovery Principal Normalization PacketIO NCC41.Metric

namespace Joint

variable {H : Rank} {s p l r q : Tape} {a : Packet} {m : NCC41.Metric}

def charge (H : Rank) (m : NCC41.Metric) (p : Tape) : ℝ :=
  (m.edges.toList.map fun e => (m.dist e.1 e.2 : ℝ) * H (see (edge e.1 e.2) p)).sum

private theorem increment (law : Laws H) {u v : ℕ} (where_sent : edge u v a) :
    NCC41.ZeroRecovery.cond H a.msg (view s l a.dst) ≤
      H (see (edge u v) (l ++ [a])) - H (see (edge u v) l) := by
  have incl : ∀ b ∈ l, edge u v b → touches a.dst b := by
    intro b _ e
    rcases where_sent with ⟨_,hd⟩ | ⟨_,hd⟩ <;> rw [hd] <;>
      rcases e with ⟨hs,ht⟩ | ⟨hs,ht⟩ <;> unfold touches <;> tauto
  have k : Knows H (view s l a.dst) (see (edge u v) l) :=
    composeRecovery law (right H _ _) (PacketIO.subset law incl)
  have d := law.diminish a.msg (see (edge u v) l) (view s l a.dst)
  rw [join_comm (see (edge u v) l)] at d
  unfold NCC41.ZeroRecovery.cond at d
  unfold Knows at k
  rw [join_swap,extend law k,k] at d
  rw [see_last,if_pos where_sent]
  exact d

private theorem budget (law : Laws H) (ok : m.Valid) (e : Link m.edges a.src a.dst) :
    charge H m l + (m.dist a.src a.dst : ℝ) *
      NCC41.ZeroRecovery.cond H a.msg (view s l a.dst) ≤ charge H m (l ++ [a]) := by
  let gain := fun z : ℕ × ℕ => (m.dist z.1 z.2 : ℝ) *
    (H (see (edge z.1 z.2) (l ++ [a])) - H (see (edge z.1 z.2) l))
  have step : charge H m (l ++ [a]) = charge H m l + (m.edges.toList.map gain).sum := by
    unfold charge
    rw [← List.sum_map_add]
    apply congrArg List.sum
    apply List.map_congr_left
    intro z _
    dsimp only [gain]
    rw [mul_sub,add_sub_cancel]
  rw [step]
  apply add_le_add le_rfl
  obtain ⟨u,v,mem,incident,price⟩ : ∃ u v, (u,v) ∈ m.edges ∧ edge u v a ∧
      m.dist a.src a.dst = m.dist u v := by
    rcases e with ha|ha
    · exact ⟨_,_,ha,.inl ⟨rfl,rfl⟩,rfl⟩
    · obtain ⟨lt,hi,_⟩ := (ok.edges_iff _ _).mp ha
      exact ⟨_,_,ha,.inr ⟨rfl,rfl⟩,ok.symm _ hi _ (lt.trans hi)⟩
  rw [price]
  refine le_trans (mul_le_mul_of_nonneg_left (increment law incident) (Nat.cast_nonneg _))
    (List.single_le_sum ?_ (gain (u,v)) (List.mem_map_of_mem (Array.mem_toList_iff.mpr mem)))
  intro x hx
  obtain ⟨z,_,rfl⟩ := List.mem_map.mp hx
  dsimp only [gain]
  rw [see_last]
  exact mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (law.mono _ _))

private theorem shifted_view (n : ℕ) (s : Tape) (P : Packet → Prop) :
    see P (s.map (shifted n)) = pad n (see (fun a => P (shifted n a)) s) := by
  induction s with
  | nil => exact (pad_nil _).symm
  | cons a s ih =>
    rw [List.map_cons, see, ih, see, pad_join]
    by_cases ha : P (shifted n a)
    · rw [if_pos ha,if_pos ha]; rfl
    · rw [if_neg ha,if_neg ha,pad_nil]

private theorem liftKnown {x y : Mask} (h : Knows H x y) :
    Knows (newH H s p) (pad p.length x) (pad p.length y) := by
  unfold Knows newH
  rw [← pad_join,pad_H,pad_H]
  exact h

private theorem prices (law : Laws H) (s p : Tape) (t : ℕ) : 0 ≤ pay H s p t :=
  sub_nonneg.mpr (law.mono _ _)

private theorem histories (s l : Tape) (a : Packet) (u : ℕ) :
    view s (l ++ [a]) u =
      if touches u a then join (view s l u) a.msg else view s l u := by
  simp only [view,see_last,← join_assoc]
  split <;> simp only [join_zero]

/-- A prefix of the new protocol need only recover the old local views. -/
private structure Prefix (H : Rank) (s p : Tape) (m : NCC41.Metric) (l q : Tape) : Prop where
  knows : ∀ u, Knows (newH H s p) (view (newS s p) q u) (pad p.length (view s l u))
  causal : PathLift.Segment (newH H s p) (newS s p) [] q
  nodes : On (fun u v => u < m.n ∧ v < m.n) q
  costed : cost (newH H s p) (fun u v => (m.dist u v : ℝ)) q ≤ charge H m l

private theorem first (law : Laws H) (m : NCC41.Metric) (s p : Tape) :
    Prefix H s p m [] [] where
  knows := by
    intro u
    simp only [view,newS,see,join_zero,shifted_view,shifted]
    unfold Knows
    rw [join_self]
  causal := .empty _
  nodes := by simp [On]
  costed := by simp [cost,charge,see,law.zero]

private theorem advance (run : Code H s p) (ok : m.Valid)
    (e : Link m.edges a.src a.dst) (split : p = l ++ a :: r) (state : Prefix H s p m l q) :
    Prefix H s p m (l ++ [a]) (q ++ [recoded l a]) := by
  have law : Laws (newH H s p) := Principal.laws run.laws (prices run.laws s p) _ _
  have ix : l.length < p.length := by rw [split,List.length_append,List.length_cons]; omega
  have item : atTime p l.length = a := by
    rw [atTime,split,List.getElem?_append_right le_rfl,Nat.sub_self]
    rfl
  have symb : sym p l.length = a.msg := congrArg Packet.msg item
  have price : pay H s p l.length = NCC41.ZeroRecovery.cond H a.msg (view s l a.dst) := by
    rw [pay,symb,item,split,List.take_left]
  have encoded : Knows (newH H s p) (pad p.length a.msg) (token l.length) := by
    rw [← symb]
    exact Principal.encode run.laws (prices run.laws s p) _ ix
  have decoded : Knows (newH H s p)
      (join (pad p.length (view s l a.dst)) (token l.length)) (pad p.length a.msg) := by
    rw [← symb]
    exact Principal.decode (Y := sym p) run.laws (prices run.laws s p) ix (by rw [symb,price])
  have send := composeRecovery law (state.knows a.src) (liftKnown (run.send l a r split))
  constructor
  · intro u
    rw [histories,histories,show touches u (recoded l a) = touches u a from rfl]
    by_cases hit : touches u a
    · rw [if_pos hit,if_pos hit,pad_join]
      have prior := extend law (state.knows u) (token l.length)
      refine joinRecovery law prior ?_
      rcases hit with hu|hu
      · subst u
        exact extend law send _
      · subst u
        exact composeRecovery law (joinRecovery law prior (right _ _ _)) decoded
    · rw [if_neg hit,if_neg hit]
      exact state.knows u
  · apply state.causal.cat
    rw [List.nil_append]
    exact .step (composeRecovery law send encoded) (.empty _)
  · intro b hb
    rcases List.mem_append.mp hb with hb|hb
    · exact state.nodes b hb
    rw [List.mem_singleton.mp hb]
    rcases e with ha|ha
    · obtain ⟨lt,hi,_⟩ := (ok.edges_iff _ _).mp ha
      exact ⟨lt.trans hi,hi⟩
    · obtain ⟨lt,hi,_⟩ := (ok.edges_iff _ _).mp ha
      exact ⟨hi,lt.trans hi⟩
  · have cheaper : newH H s p (token l.length) ≤ pay H s p l.length :=
      Principal.cheap run.laws _ _ ix
    rw [price] at cheaper
    simp only [cost,List.map_append,List.sum_append,List.map_cons,List.map_nil,
      List.sum_cons,List.sum_nil,add_zero]
    exact (add_le_add state.costed (mul_le_mul_of_nonneg_left cheaper (Nat.cast_nonneg _))).trans
      (budget run.laws ok e)

private theorem complete (run : Code H s p) (ok : m.Valid) (members : On (Link m.edges) p)
    (split : p = l ++ r) (state : Prefix H s p m l q) : ∃ t, Prefix H s p m p t := by
  induction r generalizing l q with
  | nil =>
    rw [List.append_nil] at split
    subst l
    exact ⟨q,state⟩
  | cons a r ih =>
    have e := members a (by rw [split]; simp)
    exact ih (by rw [List.append_assoc]; exact split) (advance run ok e split state)

private theorem recode (run : Code H s p) (ok : m.Valid)
    (hs : On (fun u v => u < m.n ∧ v < m.n) s) (hp : On (Link m.edges) p) :
    ∃ H' s' p', Code H' s' p' ∧ On (fun u v => u < m.n ∧ v < m.n) s' ∧
      On (fun u v => u < m.n ∧ v < m.n) p' ∧
      cost H' (fun u v => (m.dist u v : ℝ)) s' = cost H (fun u v => (m.dist u v : ℝ)) s ∧
      cost H' (fun u v => (m.dist u v : ℝ)) p' ≤ charge H m p := by
  obtain ⟨q,b⟩ := complete run ok hp (List.nil_append p).symm (first run.laws m s p)
  have law : Laws (newH H s p) := Principal.laws run.laws (prices run.laws s p) _ _
  refine ⟨newH H s p,newS s p,q,⟨law,?_,PathLift.Segment.causal.mp b.causal,?_⟩,
    ?_,b.nodes,?_,b.costed⟩
  · intro P
    unfold newH newS
    rw [shifted_view,pad_H,run.ind]
    simp only [total,List.map_map,Function.comp_def,shifted,pad_H]
  · intro a ha
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
    exact composeRecovery law (b.knows x.dst) (liftKnown (run.read x hx))
  · intro a ha
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
    exact hs x hx
  · simp only [newH,newS,cost,List.map_map,Function.comp_def,shifted,pad_H]

end Joint

/-- A normalized bound on the maximal pairs implies the joint-entropy
bound for arbitrary independent demands, including multiple sessions per pair. -/
theorem NormalBound.joint {m : NCC41.Metric} (h : NormalBound m) (valid : m.Valid)
    (pos : m.Positive) (n : 2 ≤ m.n) {H : Rank} {s p : Tape} (run : Code H s p)
    (hs : On (fun u v => u < m.n ∧ v < m.n) s) (hp : On (Link m.edges) p) :
    cost H (fun u v => (m.dist u v : ℝ)) s ≤
      (m.edges.toList.map fun e => (m.dist e.1 e.2 : ℝ) *
        H (see (PacketIO.edge e.1 e.2) p)).sum := by
  obtain ⟨H',s',p',code,ds,es,same,le⟩ := Joint.recode run valid hs hp
  rw [← same]
  refine le_trans (PathLift.reduce valid pos n code ds es ?_) le
  intro s'' p'' run' demands edges
  obtain ⟨K,a,b,norm,fresh,onE,onD,eq,below⟩ :=
    run'.normalize (d := fun i j => (m.dist i j : ℝ)) edges demands
      (fun _ _ _ => Nat.cast_nonneg _)
  rw [← eq]
  exact (h K a b norm fresh onD onE).trans below

/-- Pointwise formulation for the input law and raw, unnormalized transcripts.
Both orientations and all uses of an undirected edge enter a single entropy. -/
theorem NormalBound.joint_execution {m : NCC41.Metric} (h : NormalBound m) (valid : m.Valid)
    (pos : m.Positive) (n : 2 ≤ m.n) {Ω : Type} [Fintype Ω] {g : Diagram}
    {μ : Law Ω} {v : ℕ → Ω → ℕ} (run : Executes g μ v)
    (hs : ∀ i ∈ g.ids, g.src i < m.n ∧ g.dst i < m.n)
    (hp : ∀ t < g.length, Link m.edges (g.sender (g.dir t)) (g.receiver (g.dir t))) :
    (g.ids.map fun i => (m.dist (g.src i) (g.dst i) : ℝ) * ent μ v (g.value i)).sum ≤
      (m.edges.toList.map fun e => (m.dist e.1 e.2 : ℝ) *
        ent μ v (see (PacketIO.edge e.1 e.2) (wire g))).sum := by
  have ds : On (fun u v => u < m.n ∧ v < m.n) (sources g) := by
    intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    exact hs i hi
  have es : On (Link m.edges) (wire g) := by
    intro a ha
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp ha
    exact hp t (List.mem_range.mp ht)
  simpa only [cost,sources,List.map_map,Function.comp_def,input] using
    h.joint valid pos n (source_code run) ds es

#print axioms NormalBound.joint_execution

end PaperTools.Net
