import Gamma.Info

/-!
# Conditional independence given a set of observed stars

Take one remaining component U. The observation x contains the whole
cut transcript. Every further observed source or wire touches the
complement of U. Thus it can be read there after replaying that side
from its sources and the cut. Conditioning on x preserves the split of
the sources. This argument applies directly to normalized ranks.
-/

noncomputable section
open scoped Classical
namespace PaperTools.Net.Gamma
open NCC41.ZeroRecovery PacketIO
variable {m : NCC41.Metric}

/-- The masks a and b select source packets on opposite sides.
All pairs are checked in both orientations, including unused pairs. -/
def rectangleOK (m : NCC41.Metric) (U x a b allM : ℕ) : Bool :=
  (pairs m).all fun (t,u,v) =>
    let j := key t u v
    let l := U.testBit u
    let r := U.testBit v
    let s := t == 0
    (allM.testBit j == s) &&
    (!a.testBit j || (s && !l)) &&
    (!b.testBit j || (s && l)) &&
    (!x.testBit j || !(l && r)) &&
    (s || (l == r) || x.testBit j)

namespace Rectangle

variable {H : Rank} {s p : Tape}

private theorem no_packets {t : Tape} {P : Packet → Prop}
    (f : ∀ d ∈ t, ¬ P d) : see P t = [] := by
  induction t with
  | nil => rfl
  | cons d t ih =>
    rw [see,if_neg (f _ List.mem_cons_self),zero_join]
    exact ih (fun d' hd' => f d' (List.mem_cons_of_mem _ hd'))

/-- The joint source observation recovers all wires by deterministic replay. -/
private theorem full (run : Code H s p) (P : Packet → Prop) :
    Knows H (see (fun _ => True) s) (see P p) := by
  apply collectively run.laws
  intro d hd _
  have viewD := replay run.laws run.send (fun _ => True) d.src trivial
  have none : see (cross (fun _ => True)) p = [] := by
    exact no_packets (fun _ _ h => h Iff.rfl)
  rw [none,zero_join] at viewD
  exact composeRecovery run.laws (composeRecovery run.laws viewD (right H _ _))
    (self_mem H hd (show touches d.src d from .inl rfl))

private theorem lower {z x y : Mask} (law : Laws H) (knows : Knows H y x) :
    H (join z x) ≤ H (join z y) := by
  have h := law.mono (join z x) y
  rw [join_swap,join_comm z y,extend law knows,join_comm y z] at h
  exact h

theorem bound (run : Code H s p) (U : ℕ → Prop)
    (X Y A B : Packet → Prop)
    (leftA : ∀ d ∈ s, A d → ¬ U d.src)
    (rightB : ∀ d ∈ s, B d → U d.src)
    (src : ∀ d ∈ s, X d → ¬ (U d.src ∧ U d.dst))
    (wire : ∀ d ∈ p, Y d → ¬ (U d.src ∧ U d.dst))
    (cut_obs : ∀ d ∈ p, cross U d → Y d) :
    let z := join (see X s) (see Y p)
    H (join z (see A s)) + H (join z (see B s)) ≤
      H z + H (see (fun _ => True) s) := by
  let l := run.laws
  let C := see (cross U) p
  let L := see (fun d => ¬ U d.src) s
  let R := see (fun d => U d.src) s
  let z := join (see X s) (see Y p)
  have sep : Split H C L R := (split_cut l run.send U (initial run U)).symm
  have viewAt (u : ℕ) (h : ¬ U u) : Knows H (join C L) (view s p u) := by
    have get := replay l run.send (fun v => ¬ U v) u h
    rw [complement] at get
    exact get
  have more : Knows H (join C L) z := by
    apply joinRecovery l
    · apply collectively l
      intro d hd hx
      by_cases hu : U d.src
      · have hv : ¬ U d.dst := fun hv => src d hd hx ⟨hu,hv⟩
        exact composeRecovery l (viewAt _ hv) (run.read d hd)
      · exact composeRecovery l (right H C L) (self_mem H hd hu)
    · apply collectively l
      intro d hd hy
      obtain ⟨u,hu,ht⟩ : ∃ u, ¬ U u ∧ touches u d := by
        by_cases h : U d.src
        · exact ⟨d.dst,fun t => wire d hd hy ⟨h,t⟩,.inr rfl⟩
        · exact ⟨d.src,h,.inl rfl⟩
      exact composeRecovery l (composeRecovery l (viewAt _ hu) (right H _ _)) (self_mem H hd ht)
  have cz : Knows H z C := composeRecovery l (right H _ _) (subset l cut_obs)
  have post := sep.send l more
  unfold Split at post
  rw [join_comm C z,join_swap z C L,extend l cz L,join_swap z C R,
    extend l cz R,join_swap (join z L) C R,extend l (extend l cz L) R,cz] at post
  have both : join L R = see (fun _ => True) s := by
    unfold L R
    rw [see_union]
    exact see_eq fun d _ => iff_true_intro (or_comm.mp (Classical.em _))
  have knows : Knows H (see (fun _ => True) s) z :=
    joinRecovery l (subset l (fun _ _ _ => trivial)) (full run Y)
  rw [join_assoc z L R,both,join_comm z (see (fun _ => True) s),knows] at post
  exact (add_le_add (lower l (subset l leftA)) (lower l (subset l rightB))).trans_eq post

end Rectangle

theorem State.rectangle (c : State m) {U x a b allM : ℕ}
    (check : rectangleOK m U x a b allM = true) :
    c.h (x ||| a) + c.h (x ||| b) ≤ c.h x + c.h allM := by
  let side := fun u => U.testBit u = true
  have src (d : Packet) (hd : d ∈ c.s) :
      sel 0 allM d ∧ (sel 0 a d → ¬ side d.src) ∧ (sel 0 b d → side d.src) ∧
        (sel 0 x d → ¬ (side d.src ∧ side d.dst)) := by
    have chk := List.all_eq_true.mp check _ (source_mem c hd)
    unfold sel side
    cases h₁ : U.testBit d.src <;> cases h₂ : U.testBit d.dst <;>
      simp [h₁,h₂] at chk ⊢ <;> tauto
  have wire (d : Packet) (hd : d ∈ c.p) :
      ¬ sel 256 allM d ∧ ¬ sel 256 a d ∧ ¬ sel 256 b d ∧
        (sel 256 x d → ¬ (side d.src ∧ side d.dst)) ∧ (cross side d → sel 256 x d) := by
    have chk := List.all_eq_true.mp check _ (wire_mem c hd)
    unfold sel cross side
    cases h₁ : U.testBit d.src <;> cases h₂ : U.testBit d.dst <;>
      simp [h₁,h₂] at chk ⊢ <;> tauto
  have aEq : c.obs a = see (sel 0 a) c.s := by
    rw [obs,Rectangle.no_packets (fun d hd => (wire d hd).2.1),join_zero]
  have bEq : c.obs b = see (sel 0 b) c.s := by
    rw [obs,Rectangle.no_packets (fun d hd => (wire d hd).2.2.1),join_zero]
  have allEq : c.obs allM = see (fun _ => True) c.s := by
    rw [obs,Rectangle.no_packets (fun d hd => (wire d hd).1),join_zero]
    exact see_eq fun d hd => iff_true_intro (src d hd).1
  unfold h
  rw [c.obs_or,c.obs_or,aEq,bEq,allEq]
  exact Rectangle.bound c.run side _ _ _ _ (fun d hd => (src d hd).2.1)
    (fun d hd => (src d hd).2.2.1) (fun d hd => (src d hd).2.2.2)
    (fun d hd => (wire d hd).2.2.2.1) (fun d hd => (wire d hd).2.2.2.2)

end PaperTools.Net.Gamma
