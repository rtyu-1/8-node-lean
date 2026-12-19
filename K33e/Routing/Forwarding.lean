import K33e.Protocol.Packets
import K33e.Protocol.Cost

/-!
# Implementing integral path flows by causal forwarding

Enumerate each session's simple paths by position, allowing a session to
have no paths and a path to have no edges. Each path carries one packet.
The physical edge identity is preserved at each hop.
-/

noncomputable section

namespace K33e.Protocol.Routing

open K33e.Probability K33e.LP K33e.Cost
open scoped Classical

variable {I E V A Ω : Type} {X : A → Setoid Ω} {edges : List E} {ends : E → V × V}

structure Travels (X : A → Setoid Ω) (edges : List E) (ends : E → V × V)
    (W : Views V A) (ms : List (Event E V A)) : Prop where
  physical : ∀ m ∈ ms, Cost.Legal edges ends m
  schedule : Scheduled X (edgeGraph edges ends) W (ms.map Prod.snd)

theorem travels_append {W : Views V A} {ms ns : List (Event E V A)}
    (h : Travels X edges ends W ms)
    (k : Travels X edges ends (finish W (ms.map Prod.snd)) ns) :
    Travels X edges ends W (ms ++ ns) := by
  constructor
  · intro m hm
    exact (List.mem_append.mp hm).elim (h.physical m) (k.physical m)
  · rw [List.map_append]
    exact h.schedule.append k.schedule

theorem retain (W : Views V A) (ms : List (Send V A ℝ)) :
    ∀ z a, W z a → finish W ms z a := by
  induction ms generalizing W with
  | nil => exact fun _ _ h => h
  | cons m ms ih => exact fun z a h => ih (receive W m) z a (.inl h)

theorem along {s t : V} {p : List E} (hp : Simple edges ends s t p)
    {x : A} {k : ℕ} (f : Ω → Fin (2 ^ k)) (hf : X x = Setoid.ker f)
    (W : Views V A) (ready : Knows X W s x) :
    ∃ ms : List (Event E V A), Travels X edges ends W ms ∧
      Knows X (finish W (ms.map Prod.snd)) t x ∧
      ∀ e, load ms e = incidence usesEdge p e * (k : ℝ) := by
  induction hp generalizing W with
  | stay =>
    refine ⟨[], ⟨by simp, True.intro⟩, ready, ?_⟩
    intro e
    rw [incidence_not_mem (by simp)]
    simp [load]
  | @step u v z e p he hop _ _ fresh ih =>
    let m : Send V A ℝ := ⟨u,v,x,k⟩
    have enc : Encoded X (edgeGraph edges ends) W m :=
      ready.forward ⟨e,he,hop⟩ k f hf
    have next : Knows X (receive W m) v x := knows_of_mem X (.inr ⟨rfl,rfl⟩)
    obtain ⟨ms, ok, known, cost⟩ := ih (receive W m) next
    refine ⟨(e,m) :: ms, ⟨?_, ⟨enc, ok.schedule⟩⟩, known, ?_⟩
    · intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact ⟨he, hop, Nat.cast_nonneg _⟩
      · exact ok.physical a ha
    · intro q
      change (if e = q then (k : ℝ) else 0) + load ms q = _
      rw [cost]
      by_cases eq : e = q
      · subst q
        have miss : e ∉ p := fun h => fresh e h hop.touches_start
        rw [if_pos rfl, incidence_not_mem miss, incidence_mem List.mem_cons_self]
        ring
      rw [if_neg eq, zero_add]
      by_cases mem : q ∈ p
      · rw [incidence_mem mem, incidence_mem (List.mem_cons_of_mem _ mem)]
      · rw [incidence_not_mem mem, incidence_not_mem (by simp [mem, Ne.symm eq])]

/-- Concatenating successful transmissions retains all previously received
labels and adds their costs pointwise on the physical edges. -/
theorem sequence {J : Type} (X : A → Setoid Ω) (edges : List E) (ends : E → V × V)
    (initial : Views V A) (jobs : List J) (tag : J → A) (sink : J → V) (fee : J → E → ℝ)
    (one : ∀ j ∈ jobs, ∀ W : Views V A, (∀ z a, initial z a → W z a) →
      ∃ ms : List (Event E V A), Travels X edges ends W ms ∧
        Knows X (finish W (ms.map Prod.snd)) (sink j) (tag j) ∧
        ∀ e, load ms e = fee j e)
    (W : Views V A) (hW : ∀ z a, initial z a → W z a) :
    ∃ ms : List (Event E V A), Travels X edges ends W ms ∧
      (∀ j ∈ jobs, Knows X (finish W (ms.map Prod.snd)) (sink j) (tag j)) ∧
      ∀ e, load ms e = (jobs.map fun j => fee j e).sum := by
  induction jobs generalizing W with
  | nil => exact ⟨[], ⟨by simp, True.intro⟩, by simp, by simp [load]⟩
  | cons j js ih =>
    obtain ⟨ms, legal, head, fee₁⟩ := one j List.mem_cons_self W hW
    obtain ⟨ns, legal', tail, fee₂⟩ := ih (fun k hk => one k (List.mem_cons_of_mem _ hk))
      (finish W (ms.map Prod.snd)) (fun z a ha => retain W _ z a (hW z a ha))
    refine ⟨ms ++ ns, travels_append legal legal', ?_, ?_⟩
    · intro k hk
      rw [List.map_append, finish_append]
      rcases List.mem_cons.mp hk with rfl | hk
      · exact head.finish _
      · exact tail k hk
    · intro e
      rw [List.map_cons, List.sum_cons, ← fee₁, ← fee₂]
      simp only [load, List.map_append, List.sum_append]

open Packets

variable (paths : I → List (List E)) (k : I → List E → ℕ)

def count (i : I) := (paths i).length

def width (i : I) (j : Fin (count paths i)) := k i ((paths i).get j)

def volume (i : I) := bill (paths i) (fun _ => 1) (fun p => (k i p : ℝ))

def usage (i : I) (e : E) :=
  bill (paths i) (fun p => incidence usesEdge p e) (fun p => (k i p : ℝ))

private theorem map_positions {B : Type} (ps : List (List E)) (f : List E → B) :
    (List.finRange ps.length).map (fun j => f (ps.get j)) = ps.map f := by
  have := congrArg (List.map f) (List.map_get_finRange ps)
  rw [List.map_map] at this
  exact this

theorem volume_eq : volume paths k = bits (width paths k) := by
  funext i
  rw [bits, ← List.sum_ofFn, List.ofFn_eq_map]
  simp only [volume, bill_eq, one_mul]
  exact congrArg List.sum (map_positions (paths i) (fun p => (k i p : ℝ))).symm

theorem usage_eq (i : I) (e : E) :
    usage paths k i e = ((List.finRange (count paths i)).map
      (fun j => incidence usesEdge ((paths i).get j) e * (width paths k i j : ℝ))).sum := by
  rw [usage, bill_eq]
  exact congrArg List.sum
    (map_positions (paths i) (fun p => incidence usesEdge p e * (k i p : ℝ))).symm

variable (sessions : List I) (src dst : I → V)

/-- Run every packet of one session, starting from arbitrary retained views. -/
theorem one_session (i : I) (hi : i ∈ sessions)
    (simple : ∀ p ∈ paths i, Simple edges ends (src i) (dst i) p)
    (W : Views V (Tag (count paths)))
    (hW : ∀ z a, initial (count := count paths) sessions src z a → W z a) :
    ∃ ms : List (Event E V (Tag (count paths))),
      Travels (obs (width paths k) sessions) edges ends W ms ∧
      Knows (obs (width paths k) sessions) (finish W (ms.map Prod.snd))
        (dst i) (label (count paths) i) ∧
      ∀ e, load ms e = usage paths k i e := by
  let w := width paths k
  let X := obs w sessions
  let startW := initial (count := count paths) sessions src
  let fee (j : Fin (count paths i)) (e : E) :=
    incidence usesEdge ((paths i).get j) e * (w i j : ℝ)
  have run := sequence X edges ends startW (List.finRange (count paths i))
    (packet i) (fun _ => dst i) fee (by
      intro j _ U hU
      have knows : Knows X U (src i) (label (count paths) i) :=
        knows_of_mem X (hU _ _ ⟨List.mem_map_of_mem hi, rfl⟩)
      exact along (X := X) (x := packet i j) (k := w i j) (simple _ (List.get_mem _ j))
        (fun a => read w sessions i a j) rfl U (Packets.split w sessions knows j)) W hW
  obtain ⟨ms, valid, learned, cost⟩ := run
  refine ⟨ms, valid, combine w sessions (fun j => learned j (List.mem_finRange j)), ?_⟩
  intro e
  rw [usage_eq]
  exact cost e

/-- Any list of integer-bit path allocations is implementable as a
zero-error block with exactly the sum of packet widths on each edge. -/
theorem integral_block (nd : sessions.Nodup)
    (simple : ∀ i ∈ sessions, ∀ p ∈ paths i, Simple edges ends (src i) (dst i) p) :
    Block sessions edges ends src dst (volume paths k) (fun _ => 0)
      (fun e => bill sessions (fun _ => 1) (fun i => usage paths k i e)) := by
  let W := initial (count := count paths) sessions src
  obtain ⟨ms, valid, learned, cost⟩ := sequence (obs (width paths k) sessions)
    edges ends W sessions (label (count paths)) dst (usage paths k)
    (fun i hi => one_session paths k sessions src dst i hi (simple i hi))
    W (fun _ _ h => h)
  refine ⟨Tag (count paths), ms, valid.physical, ?_, ?_⟩
  · rw [volume_eq]
    exact (realized (width paths k) sessions src dst nd _ valid.schedule learned).randomized
  · intro e _
    simp only [cost e, bill_eq, one_mul, le_refl]

end K33e.Protocol.Routing
