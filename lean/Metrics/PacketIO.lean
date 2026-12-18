import Metrics.Packet

/-!
Cut recovery and local balance for a chronological trace. A mask need
only satisfy the polymatroid laws. This lets these lemmas run on the
rank obtained by principal extension, without taking a limit of codes.
-/

noncomputable section
open scoped Classical
namespace PaperTools.Net.PacketIO
open NCC41.ZeroRecovery

variable {H : Rank} {s p : Tape} {x y : Mask} {P Q : Packet → Prop}

def cross (U : ℕ → Prop) (a : Packet) := ¬(U a.src ↔ U a.dst)
def inside (U : ℕ → Prop) (a : Packet) := U a.src ∧ U a.dst
def edge (u v : ℕ) (a : Packet) :=
  (a.src = u ∧ a.dst = v) ∨ (a.src = v ∧ a.dst = u)

theorem left (H : Rank) (x y : Mask) : Knows H (join x y) x := by
  unfold Knows
  rw [join_swap,join_self]

theorem right (H : Rank) (x y : Mask) : Knows H (join x y) y := by
  unfold Knows
  rw [join_assoc,join_self]

theorem see_append (P : Packet → Prop) (l r : Tape) :
    see P (l ++ r) = join (see P l) (see P r) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.cons_append,see,ih,see,join_assoc]

theorem see_last (P : Packet → Prop) (l : Tape) (a : Packet) :
    see P (l ++ [a]) = join (see P l) (if P a then a.msg else []) := by
  rw [see_append,see,see,join_zero]

theorem total_last (H : Rank) (P : Packet → Prop) (l : Tape) (a : Packet) :
    total H P (l ++ [a]) = total H P l + (if P a then H a.msg else 0) := by
  simp [total]

theorem self_mem (H : Rank) {a : Packet} (m : a ∈ p) (sel : P a) :
    Knows H (see P p) a.msg := by
  suffices h : join (see P p) a.msg = see P p from congrArg H h
  induction m with
  | head =>
    rw [see,if_pos sel,join_swap,join_self]
  | tail _ _ ih =>
    rw [see,join_assoc,ih]

theorem collectively (law : Laws H) (h : ∀ a ∈ p, P a → Knows H x a.msg) :
    Knows H x (see P p) := by
  induction p with
  | nil => exact congrArg H (join_zero x)
  | cons a l ih =>
    have rest := ih (fun b hb => h b (List.mem_cons_of_mem a hb))
    rw [see]
    split
    · next ha => exact joinRecovery law (h a List.mem_cons_self ha) rest
    · exact rest

theorem subset (law : Laws H) (h : ∀ a ∈ p, P a → Q a) :
    Knows H (see Q p) (see P p) :=
  collectively law (fun a m ha => self_mem H m (h a m ha))

theorem see_eq (h : ∀ a ∈ p, P a ↔ Q a) : see P p = see Q p := by
  induction p with
  | nil => rfl
  | cons a l ih =>
    rw [see,see,ih (fun b hb => h b (List.mem_cons_of_mem a hb)),
      if_congr (h a List.mem_cons_self) rfl rfl]

theorem see_union (P Q : Packet → Prop) (p : Tape) :
    join (see P p) (see Q p) = see (fun a => P a ∨ Q a) p := by
  induction p with
  | nil => rfl
  | cons a l ih =>
    rw [see,see,see,join_swap,← join_assoc _ (if Q a then a.msg else [])]
    have aux := (join_comm (see Q l) (see P l)).trans ih
    by_cases hp : P a <;> by_cases hq : Q a <;>
      simp only [hp,hq,or_true,or_false,if_true,if_false,join_self,join_zero,
        zero_join,join_assoc,aux]

theorem initial (run : Code H s p) (U : ℕ → Prop) :
    Split H [] (see (fun a => U a.src) s) (see (fun a => ¬ U a.src) s) := by
  unfold Split
  rw [zero_join,zero_join,see_union,run.ind,run.ind,run.ind,run.laws.zero,zero_add]
  suffices h : ∀ l : Tape,
      total H (fun a => U a.src) l + total H (fun a => ¬ U a.src) l =
        total H (fun a => U a.src ∨ ¬ U a.src) l from h s
  intro l
  induction l with
  | nil => simp [total]
  | cons a l ih =>
    unfold total at *
    by_cases h : U a.src <;>
      simp only [List.map_cons,List.sum_cons,h,not_true_eq_false,not_false_eq_true,
        true_or,or_true,if_true,if_false,zero_add] <;> linarith only [ih]

theorem prefix_send {x' y' : Tape} (send : Causal H s p) (split : p = x' ++ y') : Causal H s x' := by
  intro l a r eq
  exact send l a (r ++ y') (by rw [split,eq,List.append_assoc,List.cons_append])

/-- A side of a cut can replay all of its local histories from the
crossing packets and the sources on its side. -/
theorem replay (law : Laws H) (send : Causal H s p) (U : ℕ → Prop) :
    ∀ u, U u → Knows H (join (see (cross U) p) (see (fun a => U a.src) s))
      (view s p u) := by
  induction p using List.reverseRecOn with
  | nil =>
    intro u hu
    rw [view,see,see,zero_join,join_zero]
    exact subset law (fun a _ h => h.symm ▸ hu)
  | append_singleton l a ih =>
    have prev := ih (prefix_send send (x' := l) (y' := [a]) rfl)
    have now := send l a [] rfl
    intro u hu
    rw [view,see_last (touches u),← join_assoc,see_last (cross U)]
    have prior : ∀ w, U w → Knows H
        (join (join (see (cross U) l) (if cross U a then a.msg else []))
          (see (fun b => U b.src) s)) (view s l w) := by
      intro w hw
      rw [join_swap]
      exact extend law (prev w hw) _
    refine joinRecovery law (prior u hu) ?_
    by_cases touch : touches u a
    · rw [if_pos touch]
      by_cases cut : cross U a
      · rw [if_pos cut]
        exact extend law (right H _ _) _
      · have iff : U a.src ↔ U a.dst := Classical.byContradiction cut
        have source : U a.src := by
          rcases touch with ea | eb
          · rw [ea]; exact hu
          · exact iff.mpr (eb.symm ▸ hu)
        exact composeRecovery law (prior _ source) now
    · rw [if_neg touch]
      exact congrArg H (join_zero _)

theorem complement (U : ℕ → Prop) (p : Tape) :
    see (cross (fun x => ¬ U x)) p = see (cross U) p := by
  apply see_eq
  intro a _
  unfold cross
  tauto

/-- Revealing the crossing packets one at a time preserves conditional
independence of the two groups of source packets. -/
theorem split_cut (law : Laws H) (send : Causal H s p) (U : ℕ → Prop)
    (start : Split H [] (see (fun a => U a.src) s) (see (fun a => ¬ U a.src) s)) :
    Split H (see (cross U) p) (see (fun a => U a.src) s) (see (fun a => ¬ U a.src) s) := by
  induction p using List.reverseRecOn with
  | nil => exact start
  | append_singleton l a ih =>
    have past := prefix_send send (x' := l) (y' := [a]) rfl
    have prior := ih past
    have new := send l a [] rfl
    rw [see_last]
    by_cases h : cross U a
    · rw [if_pos h]
      by_cases hu : U a.src
      · exact prior.send law (composeRecovery law (replay law past U _ hu) new)
      · have other := replay law past (fun x => ¬ U x) _ hu
        rw [complement] at other
        exact (prior.symm.send law (composeRecovery law other new)).symm
    · rw [if_neg h,join_zero]
      exact prior

theorem side (run : Code H s p) (U : ℕ → Prop) :
    Knows H (join (see (cross U) p) (see (fun a => U a.src) s)) (see (cross U) s) := by
  apply collectively run.laws
  intro a h ha
  by_cases hu : U a.src
  · exact composeRecovery run.laws (right H _ _) (self_mem H h hu)
  · have ht : U a.dst := Classical.byContradiction (fun hn => ha (iff_of_false hu hn))
    exact composeRecovery run.laws (replay run.laws run.send U _ ht) (run.read a h)

/-- A cut transcript recovers every separated source packet, including
packets travelling in opposite directions. -/
theorem cut (run : Code H s p) (U : ℕ → Prop) :
    Knows H (see (cross U) p) (see (cross U) s) := by
  have other := side run (fun x => ¬ U x)
  rw [complement,complement] at other
  exact (split_cut run.laws run.send U (initial run U)).common run.laws (side run U) other

/-- Internal source packets, along with the cut transcript, suffice to
replay the internal packets. -/
theorem internal (run : Code H s p) (U : ℕ → Prop) :
    Knows H (join (see (cross U) p) (see (inside U) s)) (see (inside U) p) := by
  have l := run.laws
  have base : Knows H (join (see (cross U) p) (see (inside U) s))
      (join (see (cross U) p) (see (fun a => U a.src) s)) := by
    refine joinRecovery l (left H _ _) (collectively l ?_)
    intro a h ha
    by_cases hd : U a.dst
    · exact composeRecovery l (right H _ _) (self_mem H h (show inside U a from ⟨ha,hd⟩))
    · have cr : cross U a := fun eq => hd (eq.mp ha)
      exact extend l (composeRecovery l (cut run U) (self_mem H h cr)) _
  apply composeRecovery l base
  apply collectively l
  intro a h ha
  have localView := replay l run.send U a.src ha.1
  have knows := composeRecovery l localView (right H _ _)
  exact composeRecovery l knows (self_mem H h (show touches a.src a from Or.inl rfl))

theorem prefix_fresh {x' y' : Tape} (fs : Fresh H s p) (split : p = x' ++ y') :
    Fresh H s x' := by
  intro l a r eq
  exact fs l a (r ++ y') (by rw [split,eq,List.append_assoc,List.cons_append])

theorem count_arrivals (send : Causal H s p) (fs : Fresh H s p) (u : ℕ) :
    H (view s p u) = H (see (fun a => a.src = u) s) + total H (fun a => a.dst = u) p := by
  induction p using List.reverseRecOn with
  | nil => simp [view,see,join_zero,total]
  | append_singleton l a ih =>
    have prev := ih (prefix_send send (x' := l) (y' := [a]) rfl)
      (prefix_fresh fs (x' := l) (y' := [a]) rfl)
    rw [total_last,← add_assoc,← prev]
    change H (join _ (see _ (l ++ [a]))) = _
    rw [see_last,← join_assoc]
    by_cases into : a.dst = u
    · subst u
      rw [if_pos (show touches a.dst a from Or.inr rfl),if_pos rfl]
      exact (sub_eq_iff_eq_add'.mp (fs l a [] rfl))
    · rw [if_neg into,add_zero]
      by_cases out : a.src = u
      · subst u
        rw [if_pos (show touches a.src a from Or.inl rfl)]
        exact send l a [] rfl
      · rw [if_neg (show ¬ touches u a from not_or.mpr ⟨out,into⟩),join_zero]
        rfl

theorem star (h : On (· ≠ ·) p) (u : ℕ) :
    see (cross (· = u)) p = see (touches u) p := by
  apply see_eq
  intro a ha
  have ne : a.src ≠ a.dst := h a ha
  unfold cross touches
  by_cases hs : a.src = u
  · exact iff_of_true (fun f => ne (hs.trans (f.mp hs).symm)) (Or.inl hs)
  · tauto

theorem node (run : Code H s p) (fs : Fresh H s p) (hs : On (· ≠ ·) s)
    (hp : On (· ≠ ·) p) (u : ℕ) :
    H (see (touches u) p) =
      total H (fun a => a.src = u) s + total H (fun a => a.dst = u) p := by
  have sep := cut run (· = u)
  rw [star hs,star hp] at sep
  have inc := subset (H := H) (p := s) (Q := touches u) (P := fun a => a.src = u)
    run.laws (fun _ _ h => Or.inl h)
  have gets := composeRecovery run.laws sep inc
  rw [← gets,join_comm]
  exact (count_arrivals run.send fs u).trans (by rw [run.ind])

theorem smaller (law : Laws H) {z : Mask} (k : Knows H z x)
    (full : NCC41.ZeroRecovery.cond H y z = H y) :
    NCC41.ZeroRecovery.cond H y x = H y := by
  have hi := law.diminish y [] x
  rw [zero_join] at hi
  unfold NCC41.ZeroRecovery.cond at hi
  rw [law.zero,zero_join,sub_zero] at hi
  have lo := law.diminish y x z
  rw [join_comm x z] at lo
  unfold NCC41.ZeroRecovery.cond at lo full
  unfold Knows at k
  rw [join_swap,extend law k,k,full] at lo
  exact le_antisymm hi lo

theorem balance (run : Code H s p) (fs : Fresh H s p) (u v : ℕ) :
    H (see (edge u v) p) = total H (edge u v) p := by
  have law := run.laws
  clear run
  induction p using List.reverseRecOn with
  | nil => exact law.zero
  | append_singleton l a ih =>
    have prev := ih (prefix_fresh fs (x' := l) (y' := [a]) rfl)
    rw [see_last,total_last,← prev]
    by_cases h : edge u v a
    · rw [if_pos h,if_pos h]
      have incl : ∀ b ∈ l, edge u v b → touches a.dst b := by
        intro b _ e
        rcases h with ⟨_,hd⟩ | ⟨_,hd⟩ <;> rw [hd] <;>
          rcases e with ⟨hs,ht⟩ | ⟨hs,ht⟩ <;> unfold touches <;> tauto
      have k : Knows H (view s l a.dst) (see (edge u v) l) :=
        composeRecovery law (right H _ _) (subset law incl)
      exact sub_eq_iff_eq_add'.mp (smaller law k (fs l a [] rfl))
    · rw [if_neg h,if_neg h,join_zero,add_zero]

end PaperTools.Net.PacketIO
