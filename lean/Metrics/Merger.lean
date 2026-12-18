import Metrics.MergerMetric

/-!
# Equal-outside-distance reduction on an actual protocol

For the two contractions the three-site price equals half the twin
distance on the shared edges. This is sufficient by the triangle
inequality. The proof uses actual feedback simulations on both children
and conservation of conditional entropy on their common cut.
-/
noncomputable section
namespace PaperTools.Merger
open Diagram NCC41.Paper NCC41.Paper.Bound NCC41.Paper.Constructive

variable {g : Diagram} {S : Finset ℕ} {d : ℕ → ℕ → ℝ}
    {Ω : Type} [Fintype Ω] {μ : Law Ω} {v : ℕ → Ω → ℕ}

private theorem filter_once {l : List ℕ} {e : ℕ} (nd : l.Nodup) (mem : e ∈ l) :
    (l.filter fun x => decide (x = e)) = [e] := by
  induction l with
  | nil => cases mem
  | cons x xs ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    by_cases same : x = e
    · subst x
      have no : (xs.filter fun x => decide (x = e)) = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro i hi
        obtain ⟨hm,eq⟩ := List.mem_filter.mp hi
        exact fresh (of_decide_eq_true eq ▸ hm)
      simp [no]
    · have rest := (List.mem_cons.mp mem).resolve_left (Ne.symm same)
      simp [same,ih tail rest]

private theorem collapse (g : Diagram) (ts : List ℕ) (p H : ℕ → ℝ)
    (nd : g.arcs.Nodup) (used : ∀ t ∈ ts, g.dir t ∈ g.arcs) :
    bill g.arcs p (fun e => ((Data.directions g.dir e ts).map H).sum) =
    (ts.map fun t => p (g.dir t) * H t).sum := by
  induction ts with
  | nil =>
    simp [Data.directions,bill]
  | cons t l ih =>
    have one : (g.arcs.filter fun e => decide (e = g.dir t)) = [g.dir t] :=
      filter_once nd (used t List.mem_cons_self)
    rw [List.map_cons,List.sum_cons,
      ← ih (fun j hj => used j (List.mem_cons_of_mem _ hj))]
    have aux : p (g.dir t) * H t = (g.arcs.map fun e =>
        if decide (e = g.dir t) then p e * H t else 0).sum := by
      rw [← Quotient.sum_filtered,one]
      simp
    rw [aux]
    clear one used nd ih
    generalize g.arcs = es
    induction es with
    | nil => simp [bill]
    | cons e es ihn =>
      simp only [bill,List.map_cons,List.sum_cons] at ihn ⊢
      rw [ihn,Data.directions]
      by_cases eq : e = g.dir t
      · subst e
        simp only [if_true,decide_true,List.map_cons,List.sum_cons]
        ring
      · simp only [if_neg (Ne.symm eq),decide_eq_true_eq,if_neg eq]
        ring

/-- Changing the total sender function outside the finite list of
directions does not change the protocol. Give every vertex an index
from which to inspect its component, including isolated sources. -/
private def limit (g : Diagram) := g.arcs.toFinset.sup id + 1

private def padded (g : Diagram) : Diagram :=
  {g with
    arcs := g.arcs.dedup
    sender := fun e => if e < limit g then g.sender e else e - limit g
    used := fun t ht => List.mem_dedup.mpr (g.used t ht)}

private theorem padded_sender (e : ℕ) (he : e ∈ g.arcs) :
    (padded g).sender e = g.sender e := by
  have h : e ≤ g.arcs.toFinset.sup id :=
    Finset.le_sup (f := id) (List.mem_toFinset.mpr he)
  exact if_pos (Nat.lt_succ_of_le h)

private theorem padded_loc (loc : Located g S) : Located (padded g) S where
  ids := loc.ids
  arcs := by
    intro e he
    have h : e ∈ g.arcs := List.mem_dedup.mp he
    rw [padded_sender e h]
    exact loc.arcs e h

private theorem padded_run (run : Executes g μ v) : Executes (padded g) μ v where
  independent := run.independent
  send := by
    intro t ht a b hs hr
    change (∀ i ∈ g.ids, g.src i = (padded g).sender (g.dir t) → _) at hs
    change (∀ j < t, g.receiver (g.dir j) = (padded g).sender (g.dir t) → _) at hr
    rw [padded_sender _ (g.used t ht)] at hs hr
    exact run.send t ht a b hs hr
  decode := run.decode

theorem merge {u w : ℕ} (run : Executes g μ v) (loc : Located g S) (met : Semi S d)
    (hu : u ∈ S) (hw : w ∈ S) (dif : u ≠ w)
    (eq : ∀ x ∈ S, x ≠ u → x ≠ w → d u x = d w x) (many : 4 ≤ S.card)
    (small : Small (S.card-1)) :
    bill g.ids (fun i => d (g.src i) (g.dst i)) (g.data μ v).r ≤
      (g.events.map fun t => d (g.sender (g.dir t)) (g.receiver (g.dir t)) *
        ent μ v (g.payload t)).sum := by
  let k := (Twins.mk u w met hu hw dif eq many).couple
  have nd : (padded g).arcs.Nodup := List.nodup_dedup _
  have src : ∀ i ∈ (padded g).ids, ∃ e, (padded g).sender e = (padded g).src i := by
    intro i _
    refine ⟨g.src i + limit g,?_⟩
    change (if g.src i + limit g < limit g then g.sender (g.src i + limit g)
      else (g.src i + limit g) - limit g) = g.src i
    rw [if_neg (Nat.not_lt_of_le (Nat.le_add_left _ _)),Nat.add_sub_cancel]
  have from_cut := k.combine (padded_run run) (padded_loc loc) small nd src
  have used : ∀ t ∈ g.events, (padded g).dir t ∈ (padded g).arcs := by
    intro t ht
    exact (padded g).used t (List.mem_range.mp (List.mem_reverse.mp ht))
  refine from_cut.trans_eq ((collapse (padded g) g.events
    (fun e => d ((padded g).sender e) (g.receiver e)) (fun t => ent μ v (g.payload t))
      nd used).trans ?_)
  apply congrArg List.sum
  apply List.map_congr_left
  intro t ht
  have hx := g.used t (List.mem_range.mp (List.mem_reverse.mp ht))
  change d ((padded g).sender (g.dir t)) (g.receiver (g.dir t)) * _ = _
  rw [padded_sender _ hx]

#print axioms merge
end PaperTools.Merger
