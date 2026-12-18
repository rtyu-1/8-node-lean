import Metrics.Packet
import Foundations.Metric

/-! Unit-price bound for causal packet protocols. Source independence at
each public prefix follows from the send rule. A nonlocal demand whose
ordered endpoint pair never occurs in the transmission schedule earns a
second charge at its receiver. -/
noncomputable section
open scoped Classical
namespace PaperTools.Net
open NCC41.ZeroRecovery
open NCC41.ZeroRecovery (cond)
namespace HopReal

variable {H : Rank} {s p : Tape}

def pub := see (fun _ => True)
def mine (s : Tape) (u : ℕ) := see (fun a => a.src = u) s
def rest (s : Tape) (u : ℕ) := see (fun a => a.src ≠ u) s
def wants (P : Packet → Prop) (s : Tape) (u : ℕ) :=
  see (fun a => P a ∧ a.dst = u) s

theorem together (P Q : Packet → Prop) (l : Tape) :
    join (see P l) (see Q l) = see (fun a => P a ∨ Q a) l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have aux (x y z w : Mask) :
        join (join x y) (join z w) = join (join x z) (join y w) := by
      rw [← join_assoc,join_swap x y z,join_assoc]
    rw [see,see,see,aux,ih]
    by_cases hp : P a <;> by_cases hq : Q a <;>
      simp [hp,hq,join_self,zero_join,join_zero]

theorem sub {P Q : Packet → Prop} {l : Tape} (h : ∀ a ∈ l, P a → Q a) :
    join (see Q l) (see P l) = see Q l := by
  rw [together]
  induction l with
  | nil => rfl
  | cons a l ih =>
    have eq : (Q a ∨ P a) = Q a := propext ⟨Or.rec id (h a List.mem_cons_self),Or.inl⟩
    rw [see,see,eq,ih (fun b hb => h _ (List.mem_cons_of_mem _ hb))]

theorem single {P : Packet → Prop} {l : Tape} {a : Packet}
    (ha : a ∈ l) (hp : P a) : join (see P l) a.msg = see P l := by
  induction ha with
  | head => rw [see,if_pos hp,join_swap,join_self]
  | tail b _ ih => rw [see,join_assoc,ih]

theorem gather (laws : Laws H) (P : Packet → Prop) (p : Tape) {z : Mask}
    (each : ∀ a ∈ p, P a → Knows H z a.msg) : Knows H z (see P p) := by
  induction p with
  | nil => exact congrArg H (join_zero _)
  | cons a p ih =>
    rw [see]
    apply joinRecovery laws
    · split
      · exact each _ List.mem_cons_self ‹_›
      · rw [join_zero]
    · exact ih (fun b hb => each _ (List.mem_cons_of_mem _ hb))

theorem addSee (P : Packet → Prop) (l : Tape) (a : Packet) :
    see P (l ++ [a]) = join (see P l) (if P a then a.msg else []) := by
  induction l with
  | nil => simp [see,join_zero,zero_join]
  | cons b l ih => rw [List.cons_append,see,see,ih,join_assoc]

theorem public_step (q : Tape) (a : Packet) :
    pub (q ++ [a]) = join (pub q) a.msg := by
  unfold pub
  rw [addSee,if_pos trivial]

theorem in_view (q : Tape) (a : Packet) (v : ℕ) :
    view s (q ++ [a]) v = if touches v a then join (view s q v) a.msg else view s q v := by
  unfold view
  rw [addSee]
  split <;> simp [join_assoc,join_zero]

theorem independent (h : Independent H s) (P Q : Packet → Prop)
    (disjoint : ∀ a ∈ s, P a → Q a → False) :
    H (join (see P s) (see Q s)) = H (see P s) + H (see Q s) := by
  rw [together,h _,h _,h _]
  clear h
  induction s with
  | nil => simp [total]
  | cons a s ih =>
    have ih' := ih (fun b hb => disjoint _ (List.mem_cons_of_mem _ hb))
    simp only [total,List.map_cons,List.sum_cons] at ih' ⊢
    rw [ih']
    by_cases hp : P a
    · simp [hp,show ¬ Q a from disjoint _ List.mem_cons_self hp,add_assoc]
    · simp [hp,add_left_comm]

theorem initial (run : Code H s p) (u : ℕ) : Split H [] (mine s u) (rest s u) := by
  unfold Split mine rest
  rw [zero_join,zero_join,run.laws.zero,zero_add,
      independent run.ind _ _ (fun _ _ h e => e h)]

theorem contains_view {u : ℕ} (q : Tape) {P : Packet → Prop}
    (mem : ∀ a ∈ s, a.src = u → P a) :
    join (join (pub q) (see P s)) (view s q u) = join (pub q) (see P s) := by
  have incl : join (pub q) (see (touches u) q) = pub q := sub (fun _ _ _ => trivial)
  unfold view
  rw [join_assoc,← join_assoc (see P s),sub mem,← join_assoc,
    join_swap (pub q),incl]

theorem through (laws : Laws H) {a b y : Mask} (inc : join a b = a)
    (kn : Knows H b y) : Knows H a y :=
  composeRecovery laws (congrArg H inc) kn

theorem split_step (run : Code H s p) (u : ℕ) (q r : Tape) (a : Packet)
    (eq : p = q ++ a :: r) (before : Split H (pub q) (mine s u) (rest s u)) :
    Split H (pub (q ++ [a])) (mine s u) (rest s u) := by
  rw [public_step]
  have send := run.send q a r eq
  by_cases hu : a.src = u
  · exact before.send run.laws (through run.laws
      (contains_view q (fun _ _ h => h.trans hu)) send)
  · exact (before.symm.send run.laws (through run.laws
      (contains_view q (fun _ _ h h' => hu (h.symm.trans h'))) send)).symm

theorem delivered (run : Code H s p) (hs : On (· ≠ ·) s)
    (final : ∀ u, Split H (pub p) (mine s u) (rest s u)) :
    total H (fun _ => True) s ≤ H (pub p) := by
  have k : Knows H (pub p) (pub s) := by
    apply gather run.laws
    intro a ha _
    apply (final a.src).common run.laws
    · rw [join_assoc]
      exact congrArg H (congrArg (join (pub p))
        (single (P := fun b => b.src = a.src) ha rfl))
    · apply through run.laws _ (run.read a ha)
      exact contains_view p (fun _ _ h e => hs _ ha (e.symm.trans h))
  have le := run.laws.mono (pub s) (pub p)
  rw [join_comm,k] at le
  exact (run.ind _).symm.le.trans le

theorem unrevealed (laws : Laws H) {z i j y : Mask} (dep : Knows H (join z i) y)
    (h : Split H z i j) : cond H y (join z j) = cond H y z := by
  have more := h.send laws dep
  unfold Split at more h
  unfold NCC41.ZeroRecovery.cond
  have f : H (join (join z y) i) = H (join z i) := by rw [join_swap]; exact dep
  have g : H (join (join (join z y) i) j) = H (join (join z i) j) := by
    rw [join_swap z y i, join_swap (join z i)]
    exact extend laws dep j
  rw [f,g,join_swap z y j] at more
  linarith only [more,h]

theorem inside_receiver {P : Packet → Prop} {a : Packet} (q : Tape)
    (distinct : a.src ≠ a.dst) (apart : ∀ i ∈ s, P i → i.src = a.src → i.dst ≠ a.dst) :
    join (join (pub q) (rest s a.src)) (join (view s q a.dst) (wants P s a.dst)) =
      join (pub q) (rest s a.src) := by
  have vw : join (join (pub q) (rest s a.src)) (view s q a.dst) =
      join (pub q) (rest s a.src) :=
    contains_view q (fun _ _ h e => distinct (e.symm.trans h))
  have inc : join (rest s a.src) (wants P s a.dst) = rest s a.src :=
    sub (fun i hi h k => apart i hi h.1 k h.2)
  rw [← join_assoc,vw,join_assoc,inc]

/-- Increment in public information plus progress on the receiver's
nonadjacent demands is bounded by one transmitted symbol. -/
theorem charge (laws : Laws H) {x v y z b : Mask}
    (unrev : cond H y (join z b) = cond H y z)
    (subset : join (join z b) (join v x) = join z b) :
    cond H y z + (cond H x v - cond H x (join v y)) ≤ H y := by
  have low := laws.diminish y (join v x) (join z b)
  rw [join_comm (join v x),subset,unrev] at low
  have high := laws.diminish y [] v
  rw [zero_join] at high
  unfold NCC41.ZeroRecovery.cond at *
  rw [zero_join,laws.zero] at high
  rw [join_swap v y x]
  linarith only [low,high]

def due (H : Rank) (P : Packet → Prop) (s q : Tape) (v : ℕ) :=
  cond H (wants P s v) (view s q v)

theorem unchanged (run : Code H s p) {q r : Tape} {a : Packet}
    (step : p = q ++ a :: r) (P : Packet → Prop) (v : ℕ) (hv : v ≠ a.dst) :
    due H P s q v = due H P s (q ++ [a]) v := by
  unfold due
  rw [in_view]
  split
  · rename_i hit
    have hu := (show a.src = v ∨ a.dst = v from hit).resolve_right (Ne.symm hv)
    subst v
    have known := run.send q a r step
    unfold NCC41.ZeroRecovery.cond
    rw [join_swap (view s q a.src) a.msg,extend run.laws known]
    rw [show H (join (view s q a.src) a.msg) = _ from known]
  · rfl

theorem step_bound (run : Code H s p) (P : Packet → Prop) (hp : On (· ≠ ·) p)
    (apart : ∀ i ∈ s, P i → ∀ a ∈ p, i.src = a.src → i.dst ≠ a.dst)
    {q r : Tape} {a : Packet} (eq : p = q ++ a :: r)
    (h : Split H (pub q) (mine s a.src) (rest s a.src)) (U : Finset ℕ) :
    H (pub (q ++ [a])) + ∑ u ∈ U, due H P s q u ≤
    H (pub q) + H a.msg + ∑ u ∈ U, due H P s (q ++ [a]) u := by
  have ha : a ∈ p := by rw [eq]; simp
  have dep : Knows H (join (pub q) (mine s a.src)) a.msg :=
    through run.laws (contains_view q (fun _ _ h' => h')) (run.send _ _ _ eq)
  have bound := charge run.laws (unrevealed run.laws dep h)
    (inside_receiver (P := P) q (hp a ha) (fun i hi h' => apart i hi h' a ha))
  have diff : (∑ u ∈ U, due H P s q u) - ∑ u ∈ U, due H P s (q ++ [a]) u ≤
      H a.msg - cond H a.msg (pub q) := by
    rw [← Finset.sum_sub_distrib]
    by_cases hu : a.dst ∈ U
    · rw [Finset.sum_eq_single_of_mem a.dst hu
        (fun v _ hne => sub_eq_zero.mpr (unchanged run eq P v hne))]
      unfold due
      rw [in_view,if_pos (show touches a.dst a from Or.inr rfl)]
      linarith only [bound]
    · rw [Finset.sum_eq_zero (fun v hv => sub_eq_zero.mpr
        (unchanged run eq P v (fun en => hu (en ▸ hv))))]
      have smaller := run.laws.diminish a.msg [] (pub q)
      rw [zero_join] at smaller
      unfold NCC41.ZeroRecovery.cond at smaller ⊢
      rw [zero_join,run.laws.zero] at smaller
      linarith only [smaller]
  unfold NCC41.ZeroRecovery.cond at diff
  rw [public_step]
  linarith only [diff]

theorem total_append (H : Rank) (q : Tape) (a : Packet) :
    total H (fun _ => True) (q ++ [a]) =
    total H (fun _ => True) q + H a.msg := by
  simp [total]

/-- Both rectangularity and the accounting inequality hold at each
prefix. The accounting variable is the residual uncertainty at receivers. -/
theorem account (run : Code H s p) (P : Packet → Prop) (hp : On (· ≠ ·) p)
    (apart : ∀ i ∈ s, P i → ∀ a ∈ p, i.src = a.src → i.dst ≠ a.dst)
    (U : Finset ℕ) (q r : Tape) (eq : p = q ++ r) :
    (∀ u, Split H (pub q) (mine s u) (rest s u)) ∧
    H (pub q) + ∑ u ∈ U, due H P s [] u ≤
    total H (fun _ => True) q + ∑ u ∈ U, due H P s q u := by
  induction q using List.reverseRecOn generalizing r with
  | nil =>
    refine ⟨initial run, ?_⟩
    simp [pub,see,run.laws.zero,total]
  | append_singleton q a ih =>
    have step : p = q ++ a :: r := by simpa using eq
    obtain ⟨spl,cum⟩ := ih _ step
    refine ⟨fun u => split_step run u _ _ _ step (spl u), ?_⟩
    have delta := step_bound run P hp apart step (spl a.src) U
    rw [total_append]
    linarith only [cum,delta]

theorem destination_sum (H : Rank) (P : Packet → Prop) (s : Tape) (U : Finset ℕ)
    (contains : ∀ a ∈ s, a.dst ∈ U) :
    ∑ u ∈ U, total H (fun a => P a ∧ a.dst = u) s = total H P s := by
  induction s with
  | nil => simp [total]
  | cons a s ih =>
    have rest := ih (fun b hb => contains _ (List.mem_cons_of_mem _ hb))
    simp only [total,List.map_cons,List.sum_cons,Finset.sum_add_distrib] at rest ⊢
    rw [rest]
    apply congrArg (fun z => z + _)
    have ha := contains a List.mem_cons_self
    rw [Finset.sum_eq_single_of_mem a.dst ha]
    · simp
    · intro u _ ne
      simp [Ne.symm ne]

theorem at_start (run : Code H s p) (hs : On (· ≠ ·) s) (P : Packet → Prop)
    (u : ℕ) : due H P s [] u = total H (fun a => P a ∧ a.dst = u) s := by
  unfold due NCC41.ZeroRecovery.cond wants view
  rw [see,join_zero,independent run.ind _ _ (fun a ha h e =>
    hs a ha (h.trans (Eq.symm e.2))),run.ind _,run.ind _]
  ring

theorem at_end (run : Code H s p) (P : Packet → Prop) (u : ℕ) :
    due H P s p u = 0 := by
  apply sub_eq_zero.mpr
  apply gather run.laws
  intro a ha e
  rw [← e.2]
  exact run.read a ha

end HopReal

open HopReal in
/-- Each source entropy is paid once. For any selected family whose
ordered source-sink pairs are absent from the schedule, it is paid twice. -/
theorem Code.unit_price {H : Rank} {s p : Tape} (run : Code H s p)
    (hs : On (· ≠ ·) s) (hp : On (· ≠ ·) p) (P : Packet → Prop)
    (apart : ∀ i ∈ s, P i → ∀ e ∈ p, i.src = e.src → i.dst ≠ e.dst) :
    total H (fun _ => True) s + total H P s ≤ total H (fun _ => True) p := by
  let U := (s.map Packet.dst).toFinset
  have contains : ∀ a ∈ s, a.dst ∈ U := fun a ha =>
    List.mem_toFinset.mpr (List.mem_map.mpr ⟨a,ha,rfl⟩)
  obtain ⟨spl,cost⟩ := account run P hp apart U p [] (List.append_nil _).symm
  simp only [at_start run hs P,at_end run P,Finset.sum_const_zero,add_zero] at cost
  rw [destination_sum H P s U contains] at cost
  exact (add_le_add (delivered run hs spl) (le_refl _)).trans cost

theorem Code.two_hop {H : Rank} {s p : Tape} (run : Code H s p)
    (hs : On (· ≠ ·) s) (hp : On (· ≠ ·) p)
    (far : ∀ i ∈ s, ∀ e ∈ p, i.src = e.src → i.dst ≠ e.dst) :
    total H (fun _ => True) s * 2 ≤ total H (fun _ => True) p := by
  rw [mul_two]
  exact run.unit_price hs hp (fun _ => True) (fun i hi _ => far i hi)

namespace HopReal
private theorem equal_cost (H : Rank) (d : ℕ → ℕ → ℝ) (p : Tape) (k : ℝ)
    (eq : ∀ a ∈ p, d a.src a.dst = k) :
    cost H d p = k * total H (fun _ => True) p := by
  induction p with
  | nil => simp [cost,total]
  | cons a p ih =>
    have rest := ih (fun b hb => eq _ (List.mem_cons_of_mem _ hb))
    simp only [cost,total,List.map_cons,List.sum_cons,if_true] at rest ⊢
    rw [eq _ List.mem_cons_self,rest,mul_add]

private theorem price_of_link {m : NCC41.Metric} (valid : m.Valid)
    {ps : Array (ℕ × ℕ)} (ord : ∀ u v, (u,v) ∈ ps → u < v ∧ v < m.n)
    {k : ℕ} (c : ∀ i ∈ ps, m.dist i.1 i.2 = k) {u v : ℕ}
    (link : NCC41.Metric.Link ps u v) : u ≠ v ∧ m.dist u v = k := by
  rcases link with fwd | bwd
  · exact ⟨(ord _ _ fwd).1.ne,c _ fwd⟩
  · obtain ⟨ord',hu⟩ := ord _ _ bwd
    exact ⟨ord'.ne', (valid.symm u hu v (ord'.trans hu)).trans (c _ bwd)⟩
end HopReal

open HopReal in
/-- Applies to both orientations of every retained edge and maximal pair.
No sorting or aggregation of repeated messages is needed. -/
theorem Code.hop_cost {H : Rank} {s p : Tape} {m : NCC41.Metric}
    (run : Code H s p) (valid : m.Valid) (two : m.TwoHop)
    (hs : On (NCC41.Metric.Link m.demands) s)
    (hp : On (NCC41.Metric.Link m.edges) p) :
    cost H (fun u v => (m.dist u v : ℝ)) s ≤
      cost H (fun u v => (m.dist u v : ℝ)) p := by
  have ds (a : Packet) (ha : a ∈ s) : a.src ≠ a.dst ∧ m.dist a.src a.dst = 2 * m.price :=
    price_of_link valid (fun i j h =>
      let pair := (valid.demands_iff i j).mp h
      ⟨pair.1,pair.2.1⟩) two.2.2 (hs _ ha)
  have es (a : Packet) (ha : a ∈ p) : a.src ≠ a.dst ∧ m.dist a.src a.dst = m.price :=
    price_of_link valid (fun i j h =>
      let pair := (valid.edges_iff i j).mp h
      ⟨pair.1,pair.2.1⟩) two.2.1 (hp _ ha)
  have far : ∀ i ∈ s, ∀ e ∈ p, i.src = e.src → i.dst ≠ e.dst := by
    intro i hi e he h₁ h₂
    have d := (ds i hi).2
    have := (es e he).2
    have := two.1
    rw [h₁,h₂] at d
    omega
  have bound := run.two_hop (fun a ha => (ds a ha).1) (fun a ha => (es a ha).1) far
  rw [equal_cost H _ s ((2 * m.price : ℕ) : ℝ)
        (fun a ha => congrArg Nat.cast (ds a ha).2),
      equal_cost H _ p (m.price : ℝ) (fun a ha => congrArg Nat.cast (es a ha).2)]
  rw [Nat.cast_mul,Nat.cast_ofNat,mul_comm (2:ℝ),mul_assoc,
    mul_comm (2:ℝ)]
  exact mul_le_mul_of_nonneg_left bound (Nat.cast_nonneg _)

#print axioms Code.unit_price
#print axioms Code.two_hop
#print axioms Code.hop_cost
end PaperTools.Net
