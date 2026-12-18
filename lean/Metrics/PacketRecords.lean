import Metrics.PacketIO

/-!
A certificate row on the rank after principal extension. We track the
selected subrecords themselves, and then enlarge each record to the
observation that determines it. There is no restriction on the packets
not chosen for the row.
-/

noncomputable section
open scoped Classical
namespace PaperTools.Net.PacketIO
open NCC41.ZeroRecovery
variable {H : Rank} {s p : Tape} {x y z : Mask}

/-- Conditioning on an observation that determines the earlier one. -/
theorem drop (law : Laws H) (k : Knows H z x) (y : Mask) :
    NCC41.ZeroRecovery.cond H y z ≤ NCC41.ZeroRecovery.cond H y x := by
  have lo := law.diminish y x z
  rw [join_comm x z] at lo
  unfold NCC41.ZeroRecovery.cond at lo
  unfold Knows at k
  rw [join_swap,extend law k,k] at lo
  exact lo

def localTape (P : Packet → Prop) (p : Tape) (u : ℕ) :=
  see (fun a => P a ∧ touches u a) p

/-- For an event in the selected subrecord the sender's incremental
cost pays for the public increment. The receiver's increment pays the
whole payload entropy, by freshness against its actual view. -/
theorem charge (law : Laws H) (fs : Fresh H s p) (hp : On (· ≠ ·) p)
    (xs : Finset ℕ) (P : Packet → Prop)
    (ends : ∀ a ∈ p, P a → a.src ∈ xs ∧ a.dst ∈ xs) :
    H (see P p) + total H P p ≤ ∑ u ∈ xs, H (localTape P p u) := by
  induction p using List.reverseRecOn with
  | nil => simp [total,localTape,see,law.zero]
  | append_singleton l a ih =>
    have prev := ih (prefix_fresh fs (x' := l) (y' := [a]) rfl)
      (fun b hb => hp b (List.mem_append_left _ hb))
      (fun b hb => ends b (List.mem_append_left _ hb))
    rw [see_last,total_last]
    by_cases selected : P a
    · rw [if_pos selected,if_pos selected]
      obtain ⟨hs,hd⟩ := ends a (by simp) selected
      have ne : a.src ≠ a.dst := hp a (by simp)
      have side : Knows H (view s l a.dst) (localTape P l a.dst) :=
        composeRecovery law (right H _ _) (subset law (fun _ _ q => q.2))
      have recv := smaller law side (fs l a [] rfl)
      have src := drop law (subset (p := l) (Q := P) (P := fun b => P b ∧ touches a.src b)
        law (fun _ _ q => q.1)) a.msg
      let r := NCC41.ZeroRecovery.cond H a.msg (localTape P l a.src)
      have step : ∀ u,
          H (localTape P (l ++ [a]) u) =
            H (localTape P l u) + ((if a.src = u then r else 0) +
              (if a.dst = u then H a.msg else 0)) := by
        intro u
        unfold localTape
        rw [see_last]
        by_cases h : a.src = u
        · subst u
          rw [if_pos (And.intro selected (show touches a.src a from Or.inl rfl)),
            if_pos rfl,if_neg ne.symm,add_zero]
          exact sub_eq_iff_eq_add'.mp (rfl : NCC41.ZeroRecovery.cond H a.msg
            (localTape P l a.src) = r)
        by_cases h' : a.dst = u
        · subst u
          rw [if_pos (And.intro selected (show touches a.dst a from Or.inr rfl)),
            if_neg ne,if_pos rfl,zero_add]
          exact sub_eq_iff_eq_add'.mp recv
        have none : ¬ (P a ∧ touches u a) := fun q => not_or.mpr ⟨h,h'⟩ q.2
        rw [if_neg none,if_neg h,if_neg h',join_zero,add_zero,add_zero]
      rw [Finset.sum_congr rfl (fun u _ => step u),Finset.sum_add_distrib,
        Finset.sum_add_distrib,Finset.sum_ite_eq,Finset.sum_ite_eq,if_pos hs,if_pos hd]
      change H (join (see P l) a.msg) - H (see P l) ≤ r at src
      linarith only [prev,src]
    · rw [if_neg selected,if_neg selected,join_zero,add_zero]
      have fixed (u : ℕ) : localTape P (l ++ [a]) u = localTape P l u := by
        unfold localTape
        rw [see_last,if_neg (fun c => selected c.1),join_zero]
      simp only [fixed]
      exact prev

theorem conditional_sum (law : Laws H) (xs : List ℕ) (X : ℕ → Mask) (z : Mask) :
    NCC41.ZeroRecovery.cond H (union (xs.map X)) z ≤
      (xs.map fun u => NCC41.ZeroRecovery.cond H (X u) z).sum := by
  induction xs with
  | nil => simp [union,NCC41.ZeroRecovery.cond,join_zero]
  | cons u l ih =>
    rw [List.map_cons,union,List.map_cons,List.sum_cons]
    have d := law.diminish (union (l.map X)) z (X u)
    unfold NCC41.ZeroRecovery.cond at *
    rw [← join_assoc]
    linarith only [d,ih]

theorem records (run : Code H s p) (fs : Fresh H s p) (hp : On (· ≠ ·) p)
    (xs : Finset ℕ) (X : ℕ → Mask) (P : Packet → Prop) (J : Mask)
    (joint : Knows H (union (xs.toList.map X)) J)
    (selected : ∀ a ∈ p, P a → a.src ∈ xs ∧ a.dst ∈ xs ∧
      Knows H (X a.src) a.msg ∧ Knows H (X a.dst) a.msg) :
    H J + total H P p ≤ ∑ u ∈ xs, H (X u) := by
  have law := run.laws
  have src := charge law fs hp xs P
    (fun a ha h => ⟨(selected a ha h).1,(selected a ha h).2.1⟩)
  have sum := conditional_sum law xs.toList X (see P p)
  rw [← List.sum_toFinset _ xs.nodup_toList,Finset.toList_toFinset] at sum
  have cost : ∀ u, NCC41.ZeroRecovery.cond H (X u) (see P p) ≤
      H (X u) - H (localTape P p u) := by
    intro u
    have k : Knows H (X u) (localTape P p u) := by
      apply collectively law
      rintro a ha ⟨h,hs|hd⟩
      · rw [← hs]; exact (selected a ha h).2.2.1
      · rw [← hd]; exact (selected a ha h).2.2.2
    have sub : Knows H (see P p) (localTape P p u) := subset law (fun _ _ q => q.1)
    apply (drop law sub _).trans
    unfold NCC41.ZeroRecovery.cond Knows at *
    rw [join_comm,k]
  have data := sum.trans (Finset.sum_le_sum (fun u _ => cost u))
  rw [Finset.sum_sub_distrib] at data
  let z := union (xs.toList.map X)
  have mono : H J ≤ H z := by
    have m := law.mono J z
    rw [join_comm,show H (join z J) = H z from joint] at m
    exact m
  have upper := law.mono z (see P p)
  rw [join_comm] at upper
  change H (join (see P p) z) - H (see P p) ≤ _ at data
  linarith only [mono,upper,data,src]

end PaperTools.Net.PacketIO
