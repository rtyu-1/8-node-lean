import Contraction.Innovation
import Contraction.Child
import Entropy.NoiseBudget

/-!
# Project a physical protocol onto a contraction by removing private innovations

Public messages are conditioned away. Write r_t for the increment at t
given all retained sources and all previous crossing transmissions.
Minimizing over sets of transmissions removes those increments from the
rank without changing the ranks of retained sources. The resulting rank
is a polymatroid. This construction makes no realizability claim about
the rank as a probability distribution.
-/
noncomputable section

namespace PaperTools
open NCC41.ZeroRecovery NCC41.Paper NCC41.Paper.Bound NCC41.Paper.Constructive
open Diagram

namespace Projection

variable {Ω : Type} [Fintype Ω] {g : Diagram} {μ : Law Ω} {v : Nat → Ω → Nat}
  {a : Child ℝ} {K L : Bits}
local notation "D" => (g.data μ v)
local notation "pub" => (Data.collect g.value K g.ids)
local notation "allM" => (Data.collect g.value L g.ids)
local notation "Evs" => (NoiseBudget.events g a.dirs)
local notation "msgs" => (retained K L g.value)
local notation "rank" => (NoiseBudget.reduced (ent μ v) pub allM Evs g.payload)

private theorem inputs (run : Executes g μ v)
    (ordered : ∀ i ∈ g.ids, K i = true → L i = true) (B : Bits) :
    rank (Data.collect msgs B g.ids) = bill g.ids (flag B) (selected K L (D).r) := by
  rw [NoiseBudget.preserve (ent_laws μ v) (collectSub g.value K L g.ids ordered)
    (selectedSub g.value K L B g.ids), NCC41.ZeroRecovery.cond, collectUnion]
  have indep (P : Bits) : ent μ v (Data.collect g.value P g.ids) = bill g.ids (flag P) (D).r := by
    rw [← g.given_eq μ v]
    exact run.entropy.independent P
  rw [indep,indep,source_cost _ _ _ _ _ ordered]

theorem code (run : Executes g μ v) (geo : Geometry g a)
    (ordered : ∀ i ∈ (D).ids, K i = true → L i = true)
    (cross : ∀ i ∈ (D).ids, K i ≠ L i → a.block ((D).src i) ≠ a.block ((D).dst i)) :
    ChildModel.Code g a msgs rank (selected K L (D).r) where
  laws := NoiseBudget.laws (ent_laws μ v) (collectSub g.value K L g.ids ordered)
  independent := inputs run ordered
  encoder := by
    intro d hd t ht
    have ht' := NoiseBudget.mem_directions ht
    have eq := Innovation.step run geo ordered hd ht
    have hit : t ∈ Evs := NoiseBudget.mem_events.mpr ⟨ht'.1,ht'.2.symm ▸ hd⟩
    apply NoiseBudget.deterministic (ent_laws μ v) (collectSub g.value K L g.ids ordered) hit
    rw [NoiseBudget.r_tape _ _ _ ht'.1.le, addPublic _ _ _ _ _ _ ordered]
    exact le_of_eq (eq.send.symm.trans eq.globalEq)
  decoder := by
    intro i hi
    dsimp only
    unfold retained
    split
    · rename_i active
      have diff : K i ≠ L i := by
        intro same
        rw [same] at active
        cases hl : L i <;> simp [hl] at active
      have known := Innovation.recover run geo hi (cross i hi diff)
      apply Tightening.recovery (ent_laws μ v)
      exact extend (ent_laws μ v) known _
    · rw [join_zero]

theorem direction (run : Executes g μ v) (geo : Geometry g a)
    (ordered : ∀ i ∈ (D).ids, K i = true → L i = true) {d : Nat} (hd : d ∈ a.dirs) :
    ChildModel.load g a msgs rank d ≤
      (D).q d (a.boundary (a.block ((D).receiver d))) K -
      (D).q d (a.boundary (a.block ((D).sender d))) L := by
  unfold ChildModel.load Data.q
  -- compare the two sums on exactly the same event list
  apply le_sub_iff_add_le.mpr
  have part (t : Nat) (ht : t ∈ (D).symbol d) :
      ChildModel.row g a msgs rank d t +
        (D).chargeAt t ((D).obs d t (a.boundary (a.block ((D).sender d))) L) ≤
        (D).chargeAt t ((D).obs d t (a.boundary (a.block ((D).receiver d))) K) := by
    have ht' := NoiseBudget.mem_directions (g := g) (d := d) ht
    have eq := Innovation.step run geo ordered hd ht
    have hit : t ∈ Evs := NoiseBudget.mem_events.mpr ⟨ht'.1,ht'.2.symm ▸ hd⟩
    have h := NoiseBudget.increment (K := pub) (L := allM) (Y := g.payload)
      (ent_laws μ v) hit (ChildModel.view g a msgs t (a.block (node (g.target d))))
    rw [NoiseBudget.r_tape _ _ _ ht'.1.le, addPublic _ _ _ _ _ _ ordered] at h
    apply le_sub_iff_add_le.mp
    rw [← max_eq_right eq.nonneg,eq.recv,eq.globalEq]
    exact h
  change (((D).symbol d).map (ChildModel.row g a msgs rank d)).sum + _ ≤ _
  generalize (D).symbol d = ts at *
  induction ts with
  | nil => simp
  | cons t ts ih =>
    simp only [List.map_cons,List.sum_cons]
    exact (add_add_add_comm _ _ _ _).le.trans (add_le_add (part t List.mem_cons_self)
      (ih fun u hu => part u (List.mem_cons_of_mem _ hu)))

end Projection

/-- The projected polymatroid is constructed internally for each physical
execution. No simulation or directional inequality is supplied by the caller. -/
theorem shannon_bound {base g : Diagram} {Ω : Type} [Fintype Ω]
    {μ : Law Ω} {v : Nat → Ω → Nat} {a : Child ℝ}
    (sg : Pairing.SameGraph base g) (run : Executes g μ v) (geo : Geometry g a)
    (lower : ShannonLower base a) (w : ℝ) (K L : Bits)
    (ok : Pairing.Permitted (g.data μ v) (.contract w a K L)) :
    Pairing.LocalBound (g.data μ v) (.contract w a K L) := by
  obtain ⟨_,prices,_,ordered,cross⟩ := ok
  have est := lower g sg _ _ _ (Projection.code run geo ordered cross)
  simp only [Pairing.LocalBound]
  rw [selectedBill]
  apply le_trans est
  unfold bill charge
  apply List.sum_le_sum
  intro d hd
  exact mul_le_mul_of_nonneg_left (Projection.direction run geo ordered hd) (prices d hd)

#print axioms Projection.code
#print axioms Projection.direction
#print axioms shannon_bound
end PaperTools
