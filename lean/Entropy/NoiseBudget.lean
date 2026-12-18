import Simulation.Tightening
import Entropy.Protocol
import Mathlib.Data.Finset.Max

/-!
# Causal rates for joint entropy tightening

An event's noise budget is computed with *all* strictly earlier events and
the complete retained and fixed source mask L as side information.  The
same budget vector is feasible simultaneously on every subfamily of events,
even after conditioning on any subtuple of L.  The proof telescopes the
chain rule in chronological order.  It never assumes a rate inequality.
-/
noncomputable section
namespace PaperTools.NoiseBudget
open NCC41.ZeroRecovery
open PaperTools.Tightening (bundle bundle_insert bundle_empty bundle_subset)
local notation "HC" => NCC41.ZeroRecovery.cond

def before (E : Finset ℕ) (t : ℕ) : Finset ℕ := E.filter (· < t)

def r (H : Mask → ℝ) (L : Mask) (E : Finset ℕ) (Y : ℕ → Mask) (t : ℕ) : ℝ :=
  HC H (Y t) (join L (bundle Y (before E t)))

variable {H : Mask → ℝ} {K L B X : Mask} {E S : Finset ℕ} {Y : ℕ → Mask}

theorem before_subset (h : S ⊆ E) (t : ℕ) : before S t ⊆ before E t :=
  fun _ hs => Finset.mem_filter.mpr
    ⟨h (Finset.mem_filter.mp hs).1, (Finset.mem_filter.mp hs).2⟩

theorem chain (H : Mask → ℝ) (L : Mask) (E : Finset ℕ) (Y : ℕ → Mask) :
    ∑ t ∈ E, r H L E Y t = HC H (bundle Y E) L := by
  induction E using Finset.induction_on_max with
  | h0 => simp [bundle_empty, NCC41.ZeroRecovery.cond, join_zero]
  | step i s gt ih =>
    have out : i ∉ s := fun hi => (lt_irrefl i) (gt i hi)
    have last : before (insert i s) i = s := by
      ext j
      rw [before, Finset.mem_filter, Finset.mem_insert]
      exact ⟨fun p => p.1.resolve_left p.2.ne, fun hj => ⟨.inr hj, gt j hj⟩⟩
    have old : ∑ t ∈ s, r H L (insert i s) Y t = ∑ t ∈ s, r H L s Y t := by
      apply Finset.sum_congr rfl
      intro t ht
      have pre : before (insert i s) t = before s t := by
        ext j
        simp only [before, Finset.mem_filter, Finset.mem_insert]
        exact ⟨fun p => ⟨p.1.resolve_left (p.2.trans (gt t ht)).ne, p.2⟩,
          fun p => ⟨.inr p.1, p.2⟩⟩
      rw [r, pre]
      rfl
    rw [Finset.sum_insert out, old, ih, r, last, bundle_insert]
    unfold NCC41.ZeroRecovery.cond
    rw [join_assoc, join_comm (bundle Y s) (Y i)]
    linarith

theorem conditioned_le (h : Laws H) {A B : Mask} (sub : join A B = B) (X : Mask) :
    HC H X B ≤ HC H X A := by
  have u := h.diminish X A B
  rw [sub] at u
  exact u

theorem r_nonneg (h : Laws H) (L : Mask) (E : Finset ℕ) (Y : ℕ → Mask) (t : ℕ) :
    0 ≤ r H L E Y t := sub_nonneg.mpr (h.mono _ _)

theorem subfamily (h : Laws H) (sub : join L B = L) (he : S ⊆ E) (Y : ℕ → Mask) (t : ℕ) :
    r H L E Y t ≤ r H B S Y t := by
  apply conditioned_le h
  have hp := bundle_subset Y (before_subset he t)
  rw [← join_assoc, join_swap B _ L, join_comm B L, sub, join_assoc, hp]

/-- Feasibility for every subfamily, not only initial segments. -/
theorem budget (h : Laws H) (sub : join L B = L) :
    ∀ S ⊆ E, ∑ t ∈ S, r H L E Y t ≤ HC H (bundle Y S) B := by
  intro S hs
  rw [← chain]
  exact Finset.sum_le_sum (fun t _ => subfamily h sub hs Y t)

/-- Tightening after conditioning on the fixed source mask K. -/
def reduced (H : Mask → ℝ) (K L : Mask) (E : Finset ℕ) (Y : ℕ → Mask) : Mask → ℝ :=
  Tightening.g H K E Y (r H L E Y)

theorem laws (h : Laws H) (sub : join L K = L) :
    Laws (reduced H K L E Y) :=
  Tightening.laws h (budget h sub)

/-- Every retained subtuple has exactly its original entropy given K. -/
theorem preserve (h : Laws H) (sub : join L K = L) (src : join L X = L) :
    reduced H K L E Y X = HC H X K := by
  have hk : join L (join K X) = L := by rw [← join_assoc, sub, src]
  exact Tightening.preserve (budget h hk)

/-- A source independent of the fixed inputs retains its entropy. -/
theorem preserve_independent (h : Laws H) (sub : join L K = L) (src : join L X = L)
    (indep : H (join K X) = H K + H X) :
    reduced H K L E Y X = H X := by
  rw [preserve h sub src, NCC41.ZeroRecovery.cond, indep, add_sub_cancel_left]

theorem recover (h : Laws H) (sub : join L K = L)
    (decode : H (join (join K B) X) = H (join K B)) :
    reduced H K L E Y (join B X) = reduced H K L E Y B := by
  have hl : Laws (reduced H K L E Y) := laws h sub
  have hh : HC (reduced H K L E Y) X B ≤ HC H X (join K B) :=
    Tightening.conditional h X B
  unfold NCC41.ZeroRecovery.cond at hh
  rw [decode, sub_self] at hh
  exact le_antisymm (sub_nonpos.mp hh) (hl.mono _ _)

theorem increment (h : Laws H) {t : ℕ} (ht : t ∈ E) (Z : Mask) :
    HC (reduced H K L E Y) (Y t) Z ≤
      max 0 (HC H (Y t) (join K Z) - r H L E Y t) :=
  Tightening.increment h ht Z

/-- Once the local input and its history reduce uncertainty to at most
the noise budget, the resulting transmission is deterministic there. -/
theorem deterministic (h : Laws H) (sub : join L K = L) {t : ℕ} (ht : t ∈ E)
    (send : HC H (Y t) (join K B) ≤ r H L E Y t) :
    reduced H K L E Y (join B (Y t)) = reduced H K L E Y B := by
  have hl : Laws (reduced H K L E Y) := laws h sub
  have u := increment (K := K) (L := L) (Y := Y) h ht B
  rw [max_eq_left (sub_nonpos.mpr send)] at u
  exact le_antisymm (sub_nonpos.mp u) (hl.mono _ _)

/-- At a receiver with a subview of the earlier symbols and L, the
positive-part correction in the general tightening inequality drops out. -/
theorem receiver (h : Laws H) {t : ℕ} (ht : t ∈ E)
    (view : join (join K B) (join L (bundle Y (before E t))) =
      join L (bundle Y (before E t))) :
    HC (reduced H K L E Y) (Y t) B ≤ HC H (Y t) (join K B) - r H L E Y t := by
  have u := increment (K := K) (L := L) (Y := Y) h ht B
  have nr : r H L E Y t ≤ HC H (Y t) (join K B) := conditioned_le h view (Y t)
  rw [max_eq_right (sub_nonneg.mpr nr)] at u
  exact u

/-- Event indices of the retained directions, in the original time scale. -/
def events (g : Diagram) (F : List ℕ) : Finset ℕ :=
  (Finset.range g.length).filter (fun t => g.dir t ∈ F)

variable {g : Diagram} {t d : ℕ}

@[simp] theorem mem_events {F : List ℕ} :
    t ∈ events g F ↔ t < g.length ∧ g.dir t ∈ F := by
  rw [events, Finset.mem_filter, Finset.mem_range]

theorem mem_directions_iff :
    t ∈ NCC41.Paper.Constructive.Data.directions g.dir d g.events ↔
      t < g.length ∧ g.dir t = d := by
  have aux (ts : List ℕ) :
      t ∈ NCC41.Paper.Constructive.Data.directions g.dir d ts ↔ t ∈ ts ∧ g.dir t = d := by
    induction ts with
    | nil => simp [NCC41.Paper.Constructive.Data.directions]
    | cons i ts ih =>
      rw [NCC41.Paper.Constructive.Data.directions]
      split
      · rename_i h
        rw [List.mem_cons, ih, List.mem_cons]
        constructor
        · rintro (rfl|⟨hm,hd⟩)
          · exact ⟨Or.inl rfl, h⟩
          · exact ⟨Or.inr hm, hd⟩
        · rintro ⟨hm,hd⟩
          exact hm.imp_right (fun h' => ⟨h',hd⟩)
      · rename_i h
        rw [ih, List.mem_cons]
        refine ⟨fun p => ⟨Or.inr p.1,p.2⟩, ?_⟩
        rintro ⟨(rfl|hm),hd⟩
        · exact (h hd).elim
        · exact ⟨hm,hd⟩
  rw [aux, Diagram.events, Diagram.earlier, List.mem_reverse, List.mem_range]

theorem mem_directions
    (ht : t ∈ NCC41.Paper.Constructive.Data.directions g.dir d g.events) :
    t < g.length ∧ g.dir t = d :=
  mem_directions_iff.mp ht

private theorem bundle_list (F ts : List ℕ) :
    bundle g.payload (ts.toFinset.filter (fun i => g.dir i ∈ F)) = g.tape F ts := by
  induction ts with
  | nil => simp [Diagram.tape]
  | cons i ts ih =>
    rw [List.toFinset_cons, Finset.filter_insert, Diagram.tape]
    by_cases hi : g.dir i ∈ F
    · rw [if_pos hi, if_pos hi, bundle_insert, ih, join_comm]
    · rw [if_neg hi, if_neg hi, ih]

/-- The numerical cut t is strict. Thus the symbol at t is never taken
as part of its own prefix, whether or not it belongs to F. -/
theorem bundle_before (F : List ℕ) (ht : t ≤ g.length) :
    bundle g.payload (before (events g F) t) = g.tape F (Diagram.earlier t) := by
  rw [← bundle_list]
  congr 1
  ext j
  rw [before, Finset.mem_filter, mem_events, Finset.mem_filter, List.mem_toFinset,
    Diagram.earlier, List.mem_reverse, List.mem_range]
  exact ⟨fun p => ⟨p.2,p.1.2⟩,fun p => ⟨⟨lt_of_lt_of_le p.1 ht,p.2⟩,p.1⟩⟩

theorem r_tape (H : Mask → ℝ) (L : Mask) (F : List ℕ) (ht : t ≤ g.length) :
    r H L (events g F) g.payload t =
      HC H (g.payload t) (join (g.tape F (Diagram.earlier t)) L) := by
  rw [r, bundle_before F ht, join_comm]

#print axioms chain
#print axioms budget
#print axioms laws
#print axioms preserve
#print axioms recover
#print axioms deterministic
#print axioms receiver
#print axioms mem_directions
#print axioms bundle_before
#print axioms r_tape

end PaperTools.NoiseBudget
end
