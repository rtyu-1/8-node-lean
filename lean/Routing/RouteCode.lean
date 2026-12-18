import Simulation.ExactInput

/-!
# Operational one-bit tests for child prices

For every directed walk, schedule its hops in order, with one bit of
message at the chosen source and singleton alphabets elsewhere. The
machine is correct on every input, and repeated edges are charged once
per traversal. No sign restriction on the edge prices is needed.
-/

noncomputable section
namespace PaperTools.Feedback
open Diagram NCC41.Paper.Bound

variable {g : Diagram} {a : Child ℝ} {s x i : ℕ} {r : ℝ}

namespace RouteCode

/-- A source bit has reached x before time t. -/
def arrived (g : Diagram) (a : Child ℝ) (s x t : ℕ) (f : ℕ → ℕ) : Prop :=
  s = x ∨ ∃ j < t, dest g a (f j) = x

private theorem prior {t : ℕ} {f f' : ℕ → ℕ} (past : arrived g a s x t f)
    (same : ∀ j < t, f' j = f j) : arrived g a s x t f' := by
  rcases past with h | ⟨j,hj,h⟩
  · exact Or.inl h
  · exact Or.inr ⟨j,hj,by rwa [same j hj]⟩

/-- The inductive path has a chronological schedule with the same cost. -/
theorem schedule (path : Route g a s x r) :
    ∃ (n : ℕ) (f : ℕ → ℕ),
      (∀ t < n, f t ∈ a.dirs) ∧
      (∀ t < n, arrived g a s (orig g a (f t)) t f) ∧
      arrived g a s x n f ∧
      ((earlier n).map (fun t => a.price (f t))).sum = r := by
  induction path with
  | nil =>
    exact ⟨0, fun _ => 0, fun t h => (Nat.not_lt_zero t h).elim,
      fun t h => (Nat.not_lt_zero t h).elim, Or.inl rfl, rfl⟩
  | @step x cost d hd start _ ih =>
    obtain ⟨n,f,retained,ready,done,paid⟩ := ih
    let f' := fun t => if t < n then f t else d
    have same : ∀ t < n, f' t = f t := fun _ h => if_pos h
    have last : f' n = d := if_neg (lt_irrefl n)
    refine ⟨n+1,f',?_,?_,Or.inr ⟨n,Nat.lt_succ_self n,by rw [last]⟩,?_⟩
    · intro t ht
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ ht) with rfl | h
      · rwa [last]
      · rw [same _ h]
        exact retained t h
    · intro t ht
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ ht) with rfl | h
      · rw [last,start]
        exact prior done same
      · rw [same _ h]
        exact prior (ready t h) (fun j hj => same j (lt_trans hj h))
    · have seq : earlier (n+1) = n :: earlier n := by
        simp [earlier,List.range_succ]
      have past : ((earlier n).map (fun t => a.price (f' t))) =
          ((earlier n).map (fun t => a.price (f t))) := by
        apply List.map_congr_left
        intro j hj
        rw [same j (List.mem_range.mp (List.mem_reverse.mp hj))]
      rw [seq,List.map_cons,List.sum_cons,past,paid,last,add_comm]

def alphabet (i j : ℕ) : Finset Bool := if i = j then Finset.univ else {false}

theorem alphabet_nonempty (i j : ℕ) : (alphabet i j).Nonempty := by
  by_cases h : i = j
  · exact ⟨false, by simp [alphabet,h]⟩
  · exact ⟨false, by simp [alphabet,h]⟩

private theorem one_bit : Real.log (2 : ℝ) / Real.log 2 = 1 :=
  div_self (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'

theorem alphabet_rate (i j : ℕ) :
    Real.log (alphabet i j).card / Real.log 2 = if i = j then 1 else 0 := by
  by_cases h : i = j
  · have card : (alphabet i j).card = 2 := by rw [alphabet,if_pos h]; decide
    rw [card, Nat.cast_ofNat, one_bit, if_pos h]
  · simp [alphabet,h]

theorem single_bill (ids : List ℕ) (nd : ids.Nodup) (coeff : ℕ → ℝ) (i : ℕ) :
    bill ids coeff (fun j => Real.log (alphabet i j).card / Real.log 2) =
      if i ∈ ids then coeff i else 0 := by
  unfold bill
  induction ids with
  | nil => simp
  | cons j js ih =>
    obtain ⟨out,nd'⟩ := List.nodup_cons.mp nd
    rw [List.map_cons,List.sum_cons,ih nd']
    dsimp only
    rw [alphabet_rate]
    by_cases h : i = j
    · subst j; simp [out]
    · simp [h]

def bit (b : Bool) : ℕ := if b then 1 else 0

private theorem bit_inj {x y : Bool} (h : bit x = bit y) : x = y := by
  cases x <;> cases y <;> simp_all [bit]

private theorem visible_bit (geo : Geometry g a) (hi : i ∈ g.ids)
    (used : ∀ j < g.length, g.dir j ∈ a.dirs)
    {t : ℕ} (ht : t ≤ g.length) (seen : arrived g a (source g a i) x t g.dir)
    {w w' : ℕ → Bool} (hv : viewEq g a (fun _ v => v i) t x w w') : w i = w' i := by
  rcases seen with src | ⟨j,hj,target⟩
  · exact hv.1 i hi src
  · exact hv.2 j hj ((geo.boundary _ _).mpr
      ⟨used j (lt_of_lt_of_le hj ht), Or.inr target⟩)

theorem forward (geo : Geometry g a) (hi : i ∈ g.ids)
    (used : ∀ j < g.length, g.dir j ∈ a.dirs)
    (ready : ∀ t < g.length, arrived g a (source g a i) (orig g a (g.dir t)) t g.dir)
    (done : arrived g a (source g a i) (sink g a i) g.length g.dir) :
    Trace g a (alphabet i) (fun _ => True) (fun _ => 2)
      (fun _ w => bit (w i)) (fun _ w => w i) := by
  constructor
  · intro _ _ _ w _ _
    cases w i <;> simp [bit]
  · intro t ht _ w w' _ _ _ _ hv
    have eq := visible_bit geo hi used ht.le (ready t ht) hv
    exact ⟨congrArg bit eq,eq⟩
  · intro _ _ _ _ _ _ _ _ _ _ eq
    exact bit_inj eq
  · intro j hj w w' _ _ h h' hv
    by_cases eq : i = j
    · subst j
      exact visible_bit geo hi used le_rfl done hv
    · have u := h j hj
      have v := h' j hj
      simp [alphabet,eq] at u v
      exact u.trans v.symm

theorem test (geo : Geometry g a) (hi : i ∈ g.ids)
    (used : ∀ j < g.length, g.dir j ∈ a.dirs)
    (ready : ∀ t < g.length, arrived g a (source g a i) (orig g a (g.dir t)) t g.dir)
    (done : arrived g a (source g a i) (sink g a i) g.length g.dir) :
    ∃ M : Machine Bool g a (fun _ => 2), ∀ w, valid g (alphabet i) w → M.correct w := by
  have load : permittedLoad g a (fun _ => 1) 1 0 (fun _ => 2) := by
    intro t _ _
    simp [one_bit]
  obtain ⟨M,_,hm⟩ := executable false load (forward geo hi used ready done)
  exact ⟨M,fun _ validRow => hm.evaluate geo trivial validRow⟩

private theorem schedule_cost (n : ℕ) (f : ℕ → ℕ) (used : ∀ t < n, f t ∈ a.dirs) :
    ((earlier n).map fun t => if f t ∈ a.dirs then
      a.price (f t) * (Real.log ((2:ℕ):ℝ) / Real.log 2) else 0).sum =
    ((earlier n).map fun t => a.price (f t)).sum := by
  apply congrArg List.sum
  apply List.map_congr_left
  intro t ht
  rw [if_pos (used t (List.mem_range.mp (List.mem_reverse.mp ht))),Nat.cast_ofNat,one_bit,mul_one]

end RouteCode

/-- A cost inequality valid for *all* executable zero-error codes must
charge a session no more than the cost of any directed route for it.
This includes the empty route when the endpoints share a block. -/
theorem route_price {g : Diagram} {a : Child ℝ} (geo : Geometry g a) (lower : ExactLower g a)
    {i : ℕ} (hi : i ∈ g.ids) {r : ℝ} (path : Route g a (source g a i) (sink g a i) r) :
    a.coeff i ≤ r := by
  obtain ⟨m,f,retained,ready,done,paid⟩ := RouteCode.schedule path
  have used : ∀ t < m, f t ∈ g.arcs :=
    fun t ht => ((geo.directions _).mp (retained t ht)).1
  let g' : Diagram := { g with length := m, dir := f, used := used }
  have same : Pairing.SameGraph g g' := ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  have geo' : Geometry g' a :=
    ⟨geo.unique,geo.directions,geo.boundary,geo.source⟩
  obtain ⟨M,ok⟩ := RouteCode.test (i := i) geo' hi retained ready done
  have bound := lower g' same Bool inferInstance (RouteCode.alphabet i)
    (RouteCode.alphabet_nonempty i) (fun _ => 2) M ok
  rw [RouteCode.single_bill g'.ids g'.ids_unique, if_pos (show i ∈ g'.ids from hi)] at bound
  exact bound.trans_eq ((RouteCode.schedule_cost m f retained).trans paid)

#print axioms route_price
end PaperTools.Feedback
end
