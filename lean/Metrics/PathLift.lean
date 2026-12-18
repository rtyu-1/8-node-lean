import Metrics.Packet
import Foundations.Metric

/-! Session extension and replacement of each send by a sequence of relays.
The source tape and event tape keep their original order and multiplicities.
A walk is expanded only after its sender has recovered the payload. -/

noncomputable section
open scoped Classical
namespace PaperTools.Net.PathLift
open NCC41.ZeroRecovery
variable {H : Rank} {s p q r : Tape} {u v : ℕ} {x y : Mask}
  {d : ℕ → ℕ → ℝ} {E D : ℕ → ℕ → Prop}

private theorem self (H : Rank) (x : Mask) : Knows H x x := by
  rw [Knows, join_self]

private theorem left (H : Rank) (x y : Mask) : Knows H (join x y) x := by
  rw [Knows, join_swap, join_self]

private theorem right (H : Rank) (x y : Mask) : Knows H (join x y) y := by
  rw [Knows, join_assoc, join_self]

private theorem member (laws : Laws H) {P : Packet → Prop} {a : Packet}
    (mem : a ∈ s) (take : P a) : Knows H (see P s) a.msg := by
  induction mem with
  | head => rw [see, if_pos take]; exact left _ _ _
  | tail _ _ ih =>
    rw [see]
    exact composeRecovery laws (right _ _ _) ih

private theorem joint (laws : Laws H) {P : Packet → Prop}
    (h : ∀ a ∈ s, P a → Knows H x a.msg) : Knows H x (see P s) := by
  induction s with
  | nil => rw [Knows,see,join_zero]
  | cons a t ih =>
    rw [see]
    apply joinRecovery laws
    · split
      · exact h a List.mem_cons_self ‹P a›
      · rw [join_zero]
    · exact ih fun b hb => h b (List.mem_cons_of_mem _ hb)

private theorem from_source (laws : Laws H) {a : Packet} (mem : a ∈ s) (p : Tape) :
    Knows H (view s p a.src) a.msg :=
  composeRecovery laws (left _ _ _) (member laws mem rfl)

private theorem from_event (laws : Laws H) {a : Packet} (mem : a ∈ p) (s : Tape)
    (atEnd : touches u a) : Knows H (view s p u) a.msg :=
  composeRecovery laws (right _ _ _) (member laws mem atEnd)

private theorem see_app (P : Packet → Prop) (p q : Tape) :
    see P (p ++ q) = join (see P p) (see P q) := by
  induction p with
  | nil => rfl
  | cons a t ih => rw [List.cons_append,see,see,ih,join_assoc]

private theorem view_app (s p q : Tape) (u : ℕ) :
    view s (p ++ q) u = join (view s p u) (see (touches u) q) := by
  unfold view
  rw [see_app,join_assoc]

private theorem persist (laws : Laws H) (q : Tape)
    (h : Knows H (view s p u) x) : Knows H (view s (p ++ q) u) x := by
  rw [view_app]
  exact extend laws h _

/-- Run the events of the second tape starting at the end of the first. -/
inductive Segment (H : Rank) (s : Tape) : Tape → Tape → Prop
  | empty (p : Tape) : Segment H s p []
  | step {p : Tape} {a : Packet} {r : Tape} :
      Knows H (view s p a.src) a.msg → Segment H s (p ++ [a]) r →
      Segment H s p (a :: r)

theorem Segment.iff : Segment H s p q ↔
    ∀ l a r, q = l ++ a :: r → Knows H (view s (p ++ l) a.src) a.msg := by
  induction q generalizing p with
  | nil =>
    constructor
    · intro _ l a r eq
      simp at eq
    · exact fun _ => .empty _
  | cons a q ih =>
    constructor
    · intro run l b r eq
      cases run with
      | step send rest =>
        cases l with
        | nil =>
          cases eq
          simpa only [List.append_nil] using send
        | cons c l =>
          obtain ⟨rfl,eq'⟩ := List.cons.inj eq
          simpa only [List.append_assoc,List.singleton_append] using ih.mp rest l b r eq'
    · intro h
      apply Segment.step
      · simpa only [List.append_nil] using h [] a q rfl
      · apply ih.mpr
        intro l b r eq
        simpa only [List.append_assoc,List.singleton_append] using
          h (a :: l) b r (by rw [List.cons_append,eq])

theorem Segment.causal : Segment H s [] p ↔ Causal H s p := by
  rw [Segment.iff]
  simp only [List.nil_append,Causal]

theorem Segment.cat (a : Segment H s p q) (b : Segment H s (p ++ q) r) :
    Segment H s p (q ++ r) := by
  induction a with
  | empty => simpa using b
  | step send _ ih =>
    rw [List.cons_append]
    exact .step send (ih (by simpa only [List.append_assoc,List.singleton_append] using b))

private theorem append_cost (H : Rank) (d : ℕ → ℕ → ℝ) (p q : Tape) :
    cost H d (p ++ q) = cost H d p + cost H d q := by
  simp only [cost,List.map_append,List.sum_append]

private theorem append_on (a : On E p) (b : On E q) : On E (p ++ q) := by
  intro t ht
  exact (List.mem_append.mp ht).elim (a t) (b t)

/-- The price is the sum of the directed costs of the chosen walk. -/
inductive Travel (E : ℕ → ℕ → Prop) (d : ℕ → ℕ → ℝ) : ℕ → ℕ → ℝ → Prop
  | same (u) : Travel E d u u 0
  | arc {u v} : E u v → Travel E d u v (d u v)
  | chain {u v w r t} : Travel E d u v r → Travel E d v w t → Travel E d u w (r+t)

/-- Turn an abstract walk into a list of causally legal copies. -/
theorem Travel.relay (laws : Laws H) {w : ℝ} (t : Travel E d u v w)
    (known : Knows H (view s p u) x) :
    ∃ q, On E q ∧ cost H d q = w * H x ∧ Segment H s p q ∧
      Knows H (view s (p ++ q) v) x := by
  induction t generalizing p with
  | same u => exact ⟨[], by simp [On], by simp [cost], .empty _, by simpa using known⟩
  | @arc u v e =>
    let a : Packet := ⟨u,v,x⟩
    refine ⟨[a], ?_, ?_, .step known (.empty _), ?_⟩
    · intro t ht
      rw [List.mem_singleton.mp ht]
      exact e
    · simp [cost,a]
    · exact from_event laws (a := a) (List.mem_append_right p List.mem_cons_self) s (.inr rfl)
  | @chain u v z w t _ _ ih₁ ih₂ =>
    obtain ⟨q,eq,cq,rq,kq⟩ := ih₁ known
    obtain ⟨r,er,cr,rr,kr⟩ := ih₂ kq
    refine ⟨q ++ r, append_on eq er, ?_, rq.cat rr, ?_⟩
    · rw [append_cost,cq,cr,add_mul]
    · rwa [← List.append_assoc]

def Along (E : ℕ → ℕ → Prop) (d : ℕ → ℕ → ℝ) (q : Tape) :=
  On (fun u v => Travel E d u v (d u v)) q


/-- Deliver a batch whose senders are already ready at the start. -/
theorem batch (laws : Laws H) (paths : Along E d q)
    (ready : ∀ a ∈ q, Knows H (view s p a.src) a.msg) :
    ∃ r, On E r ∧ cost H d r = cost H d q ∧ Segment H s p r ∧
      ∀ a ∈ q, Knows H (view s (p ++ r) a.dst) a.msg := by
  induction q generalizing p with
  | nil => exact ⟨[],by simp [On],rfl,.empty _,by simp⟩
  | cons a q ih =>
    obtain ⟨u,eu,cu,ru,ku⟩ :=
      (paths a List.mem_cons_self).relay laws (ready a List.mem_cons_self)
    obtain ⟨v,ev,cv,rv,kv⟩ :=
      ih (p := p ++ u) (fun b hb => paths b (List.mem_cons_of_mem _ hb))
        (fun b hb => persist laws u (ready b (List.mem_cons_of_mem _ hb)))
    refine ⟨u ++ v,append_on eu ev,?_,ru.cat rv,?_⟩
    · rw [append_cost,cu,cv]
      simp only [cost,List.map_cons,List.sum_cons]
    · intro b hb
      rw [← List.append_assoc]
      rcases List.mem_cons.mp hb with rfl | h
      · exact persist laws v ku
      · exact kv b h

/-- Every old observation can be reconstructed from the new one. -/
def Covers (H : Rank) (s p s' p' : Tape) :=
  ∀ u, Knows H (view s' p' u) (view s p u)

/-- One old event may expand into several events. The next old encoder
is legal once all old views are known, including at both ends. -/
theorem relayTrace (laws : Laws H) {s' p' : Tape}
    (paths : Along E d q) (send : Segment H s p q) (prev : Covers H s p s' p') :
    ∃ r, On E r ∧ cost H d r = cost H d q ∧ Segment H s' p' r ∧
      Covers H s (p ++ q) s' (p' ++ r) := by
  induction send generalizing p' with
  | empty => exact ⟨[],by simp [On],rfl,.empty _,by simpa using prev⟩
  | @step p a q emit _ ih =>
    have start : Knows H (view s' p' a.src) a.msg := composeRecovery laws (prev _) emit
    obtain ⟨u,eu,cu,ru,ku⟩ := (paths a List.mem_cons_self).relay laws start
    have next : Covers H s (p ++ [a]) s' (p' ++ u) := by
      intro x
      rw [view_app s]
      apply joinRecovery laws (persist laws u (prev x))
      apply joint laws
      intro b hb incident
      rw [List.mem_singleton.mp hb] at incident ⊢
      rcases incident with rfl | rfl
      · exact persist laws u start
      · exact ku
    obtain ⟨v,ev,cv,rv,kv⟩ :=
      ih (fun b hb => paths b (List.mem_cons_of_mem _ hb)) next
    refine ⟨u ++ v,append_on eu ev,?_,ru.cat rv,?_⟩
    · rw [append_cost,cu,cv]
      simp only [cost,List.map_cons,List.sum_cons]
    · simpa only [List.append_assoc,List.singleton_append] using kv


/-- The replacement plan keeps the original message in each session. -/
def stretch (f : Packet → ℕ × ℕ) (a : Packet) : Packet :=
  ⟨(f a).1,(f a).2,a.msg⟩

def firstLeg (f : Packet → ℕ × ℕ) (a : Packet) : Packet :=
  ⟨(f a).1,a.src,a.msg⟩

def lastLeg (f : Packet → ℕ × ℕ) (a : Packet) : Packet :=
  ⟨a.dst,(f a).2,a.msg⟩

theorem stretch_independent (ind : Independent H s) (f : Packet → ℕ × ℕ) :
    Independent H (s.map (stretch f)) := by
  intro P
  have eq (l : Tape) : see P (l.map (stretch f)) = see (fun a => P (stretch f a)) l := by
    induction l with
    | nil => rfl
    | cons a r ih => rw [List.map_cons,see,see,ih]; rfl
  rw [eq,ind]
  simp only [total,List.map_map,Function.comp_def,stretch]

theorem stretch_price (H : Rank) {f : Packet → ℕ × ℕ}
    (h : ∀ a ∈ s, d (f a).1 (f a).2 = d (f a).1 a.src + d a.src a.dst + d a.dst (f a).2) :
    cost H d (s.map (stretch f)) =
      cost H d (s.map (firstLeg f)) + cost H d s + cost H d (s.map (lastLeg f)) := by
  induction s with
  | nil => simp [cost]
  | cons a s ih =>
    have rest := ih fun b hb => h b (List.mem_cons_of_mem _ hb)
    simp only [cost,List.map_cons,List.sum_cons,stretch,firstLeg,lastLeg] at rest ⊢
    rw [h a List.mem_cons_self,add_mul,add_mul]
    linarith only [rest]

/-- Deliver the prefix legs, replay the old protocol with relays, then
deliver the suffix legs. The extra price on both sides is identical. -/
theorem transform (run : Code H s p) (paths : Along E d p)
    {f : Packet → ℕ × ℕ} (pairs : ∀ a ∈ s, D (f a).1 (f a).2)
    (before : Along E d (s.map (firstLeg f))) (after : Along E d (s.map (lastLeg f)))
    (exactPrice : ∀ a ∈ s, d (f a).1 (f a).2 = d (f a).1 a.src + d a.src a.dst + d a.dst (f a).2) :
    ∃ s' p', Code H s' p' ∧ On D s' ∧ On E p' ∧
      cost H d p' - cost H d s' = cost H d p - cost H d s := by
  let s' := s.map (stretch f)
  have initial : ∀ a ∈ s.map (firstLeg f), Knows H (view s' [] a.src) a.msg := by
    intro b hb
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hb
    exact from_source run.laws (List.mem_map_of_mem (f := stretch f) ha) []
  obtain ⟨q₁,e₁,c₁,r₁,k₁⟩ := batch run.laws before initial
  have prev : Covers H s [] s' ([] ++ q₁) := by
    intro u
    change Knows _ _ (join _ [])
    rw [join_zero]
    apply joint run.laws
    intro a ha h
    subst u
    exact k₁ _ (List.mem_map_of_mem (f := firstLeg f) ha)
  obtain ⟨q₂,e₂,c₂,r₂,k₂⟩ := relayTrace run.laws paths (Segment.causal.mpr run.send) prev
  have final : ∀ a ∈ s.map (lastLeg f), Knows H (view s' (([] ++ q₁) ++ q₂) a.src) a.msg := by
    intro b hb
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hb
    exact composeRecovery run.laws (k₂ a.dst) (run.read a ha)
  obtain ⟨q₃,e₃,c₃,r₃,k₃⟩ := batch run.laws after final
  refine ⟨s',q₁ ++ q₂ ++ q₃,⟨run.laws,stretch_independent run.ind f,
    Segment.causal.mp ((r₁.cat r₂).cat r₃),?_⟩,?_,append_on (append_on e₁ e₂) e₃,?_⟩
  · intro b hb
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hb
    exact k₃ (lastLeg f a) (List.mem_map_of_mem (f := lastLeg f) ha)
  · intro b hb
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hb
    exact pairs a ha
  · dsimp only [s']
    rw [append_cost,append_cost,c₁,c₂,c₃,stretch_price H exactPrice]
    linarith


theorem reduce_real {R : ℕ → Prop}
    (paths : ∀ u v, R u → R v → Travel E d u v (d u v))
    (maximal : ∀ u v, R u → R v → ∃ a b, R a ∧ R b ∧ D a b ∧
      d a b = d a u + d u v + d v b)
    (run : Code H s p) (hs : On (fun u v => R u ∧ R v) s)
    (hp : On (fun u v => R u ∧ R v) p)
    (bound : ∀ s' p', Code H s' p' → On D s' → On E p' → cost H d s' ≤ cost H d p') :
    cost H d s ≤ cost H d p := by
  have pick : ∀ a : Packet, ∃ z : ℕ × ℕ, a ∈ s →
      R z.1 ∧ R z.2 ∧ D z.1 z.2 ∧
      d z.1 z.2 = d z.1 a.src + d a.src a.dst + d a.dst z.2 := by
    intro a
    by_cases ha : a ∈ s
    · obtain ⟨u,v,h⟩ := maximal a.src a.dst (hs a ha).1 (hs a ha).2
      exact ⟨(u,v),fun _ => h⟩
    · exact ⟨(0,0),fun h => (ha h).elim⟩
  choose f hf using pick
  have onp : Along E d p := fun a ha => paths _ _ (hp a ha).1 (hp a ha).2
  have pre : Along E d (s.map (firstLeg f)) := by
    intro b hb
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hb
    exact paths _ _ (hf a ha).1 (hs a ha).1
  have post : Along E d (s.map (lastLeg f)) := by
    intro b hb
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hb
    exact paths _ _ (hs a ha).2 (hf a ha).2.1
  obtain ⟨s',p',code,ds,es,eq⟩ :=
    transform run onp (f := f) (fun a ha => (hf a ha).2.2.1) pre post
      (fun a ha => (hf a ha).2.2.2)
  exact sub_nonneg.mp (eq ▸ sub_nonneg.mpr (bound s' p' code ds es) :
    0 ≤ cost H d p - cost H d s)

open NCC41
variable {m : Metric}

theorem fromWalk {w : ℕ} (walk : m.Walk u v w) :
    Travel (Metric.Link m.edges) (fun i j => (m.dist i j : ℝ)) u v (w : ℝ) := by
  induction walk with
  | refl u _ => rw [Nat.cast_zero]; exact .same _
  | edge u v _ _ link => exact .arc link
  | join _ _ ih₁ ih₂ => rw [Nat.cast_add]; exact .chain ih₁ ih₂

/-- Local messages can also be extended. First pick a distinct site
and then extend the ordered pair to a maximal one. -/
theorem maximal_all (valid : m.Valid) (pos : m.Positive) (n : 2 ≤ m.n)
    (u v : ℕ) (hu : u < m.n) (hv : v < m.n) :
    ∃ a b, a < m.n ∧ b < m.n ∧ Metric.Link m.demands a b ∧
      m.dist a b = m.dist a u + m.dist u v + m.dist v b := by
  by_cases h : u = v
  · subst v
    obtain ⟨w,hw,neq⟩ : ∃ w, w < m.n ∧ u ≠ w := by
      by_cases h0 : u = 0
      · exact ⟨1, by omega, by omega⟩
      · exact ⟨0, by omega, h0⟩
    obtain ⟨a,b,ha,hb,hd,eq⟩ := valid.extendsToDemand pos u w hu hw neq
    refine ⟨a,b,ha,hb,hd,?_⟩
    have t := valid.triangle u hu b hb w hw
    have t' := valid.triangle a ha b hb u hu
    have z := valid.diag u hu
    omega
  · exact valid.extendsToDemand pos u v hu hv h

/-- A bound on the two literal support arrays applies to every
protocol on the original sites. No extra local simulation is needed. -/
theorem reduce (valid : m.Valid) (pos : m.Positive) (n : 2 ≤ m.n)
    (run : Code H s p) (hs : On (fun u v => u < m.n ∧ v < m.n) s)
    (hp : On (fun u v => u < m.n ∧ v < m.n) p)
    (bound : ∀ s' p', Code H s' p' → On (Metric.Link m.demands) s' →
      On (Metric.Link m.edges) p' →
      cost H (fun u v => (m.dist u v : ℝ)) s' ≤ cost H (fun u v => (m.dist u v : ℝ)) p') :
    cost H (fun u v => (m.dist u v : ℝ)) s ≤ cost H (fun u v => (m.dist u v : ℝ)) p := by
  refine reduce_real (R := fun u => u < m.n) (E := Metric.Link m.edges)
    (D := Metric.Link m.demands) (fun u v hu hv => fromWalk (valid.realizes pos u v hu hv))
    ?_ run hs hp bound
  intro u v hu hv
  obtain ⟨a,b,ha,hb,link,eq⟩ := maximal_all valid pos n u v hu hv
  exact ⟨a,b,ha,hb,link, by simp only [eq, Nat.cast_add]⟩

end PaperTools.Net.PathLift
