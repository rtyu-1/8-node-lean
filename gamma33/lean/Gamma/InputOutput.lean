import Gamma.Info

/-!
# Input–output inequalities for groups of vertices

Keep both the sources in the group and its entire incident transcript.
A transmission sent in the group is already determined by this joint
observation. Only transmissions entering from outside can increase its rank.
-/
noncomputable section
open scoped Classical
namespace PaperTools.Net.Gamma
open NCC41.ZeroRecovery PacketIO

/-- The first mask selects all incident transmissions, and the second
selects the initial sources and the incoming transmissions. -/
def ioOK (m : NCC41.Metric) (x y U : ℕ) : Bool :=
  (pairs m).all fun (b,i,j) =>
    if b = 0 then
      !x.testBit (key 0 i j) && (y.testBit (key 0 i j) == U.testBit i)
    else
      (x.testBit (key 256 i j) == (U.testBit i || U.testBit j)) &&
      (y.testBit (key 256 i j) == (!U.testBit i && U.testBit j))

private theorem group_bound {H : Rank} {s p : Tape} (law : Laws H) (send : Causal H s p)
    (U : ℕ → Prop) (S X Y : Packet → Prop)
    (hs : ∀ a ∈ s, S a ↔ U a.src)
    (hp : ∀ a ∈ p, (X a ↔ U a.src ∨ U a.dst) ∧ (Y a ↔ ¬ U a.src ∧ U a.dst)) :
    H (join (see S s) (see X p)) ≤ H (see S s) + total H Y p := by
  induction p using List.reverseRecOn with
  | nil => simp [see,join_zero,total]
  | append_singleton l a ih =>
    have prev := ih (prefix_send send (x' := l) (y' := [a]) rfl)
      (fun b hb => hp b (List.mem_append_left _ hb))
    obtain ⟨hx,hy⟩ := hp a (List.mem_append_right _ List.mem_cons_self)
    rw [see_last,← join_assoc,total_last,← add_assoc]
    by_cases hu : U a.src
    · rw [if_pos (hx.mpr (.inl hu)),if_neg (fun h => (hy.mp h).1 hu),add_zero]
      have knows : Knows H (join (see S s) (see X l)) (view s l a.src) := by
        refine joinRecovery law (composeRecovery law (left H _ _) (subset law ?_))
          (composeRecovery law (right H _ _) (subset law ?_))
        · intro b hb h
          exact (hs b hb).mpr (h.symm ▸ hu)
        · intro b hb h
          apply (hp b (List.mem_append_left _ hb)).1.mpr
          rcases h with e | e
          · exact .inl (e.symm ▸ hu)
          · exact .inr (e.symm ▸ hu)
      rw [composeRecovery law knows (send l a [] rfl)]
      exact prev
    · by_cases hv : U a.dst
      · rw [if_pos (hx.mpr (.inr hv)),if_pos (hy.mpr ⟨hu,hv⟩)]
        have marginal := sub_swap (law.diminish a.msg [] (join (see S s) (see X l)))
        rw [zero_join,zero_join,law.zero,add_zero,add_comm (H a.msg)] at marginal
        exact marginal.trans (add_le_add_right prev _)
      · rw [if_neg (fun h => (not_or.mpr ⟨hu,hv⟩) (hx.mp h)),
            if_neg (fun h => hv (hy.mp h).2),join_zero,add_zero]
        exact prev

theorem State.io {m : NCC41.Metric} (c : State m) {x y U : ℕ}
    (ok : ioOK m x y U = true) : c.h x ≤ c.units y := by
  have src (a : Packet) (ha : a ∈ c.s) :
      ¬ sel 0 x a ∧ (sel 0 y a ↔ U.testBit a.src = true) := by
    have h := List.all_eq_true.mp ok _ (source_mem c ha)
    simp at h
    simp [sel,h.1,h.2]
  have events (a : Packet) (ha : a ∈ c.p) :
      (sel 256 x a ↔ U.testBit a.src = true ∨ U.testBit a.dst = true) ∧
      (sel 256 y a ↔ ¬ U.testBit a.src = true ∧ U.testBit a.dst = true) := by
    have h := List.all_eq_true.mp ok _ (wire_mem c ha)
    simp at h
    simp [sel,h.1,h.2]
  have bound := group_bound c.run.laws c.run.send (fun i => U.testBit i = true)
    (sel 0 y) (sel 256 x) (sel 256 y) (fun a ha => (src a ha).2) events
  rw [c.run.ind] at bound
  have init : Knows c.H (see (sel 0 y) c.s) (see (sel 0 x) c.s) :=
    subset c.run.laws (fun a ha hx => False.elim ((src a ha).1 hx))
  have mono := c.run.laws.mono (c.obs x) (see (sel 0 y) c.s)
  rw [State.obs,join_comm _ (see (sel 0 y) c.s),← join_assoc,join_swap,extend c.run.laws init] at mono
  exact mono.trans bound

end PaperTools.Net.Gamma
