import Gamma.State

/-!
A balance witness contains the observation mask x, the charged mask y,
and a tag. Tag 0 selects independent demands. Tags 1 through 16 denote the
star of vertex (tag - 1). Tag 17 + 16*u + v denotes the bidirectional record
of edge uv. The tests concern every possible directed pair, even if the
execution has no packet on that pair.
-/

noncomputable section
open scoped Classical
namespace PaperTools.Net.Gamma
open NCC41.ZeroRecovery NCC41.Metric
variable {m : NCC41.Metric}

def balanceOK (m : NCC41.Metric) (x y kind : ℕ) : Bool :=
  if kind = 0 then
    x == y && (oriented m.edges).all fun e => !x.testBit (key 256 e.1 e.2)
  else if kind ≤ 16 then
    let u := kind - 1
    (pairs m).all fun (b,i,j) =>
      if b = 0 then !x.testBit (key 0 i j) && (y.testBit (key 0 i j) == (i == u))
      else
        (x.testBit (key 256 i j) == (i == u || j == u)) &&
        (y.testBit (key 256 i j) == (j == u))
  else
    let u := (kind - 17) / 16
    let v := (kind - 17) % 16
    x == y && (pairs m).all fun (b,i,j) =>
      if b = 0 then !x.testBit (key 0 i j)
      else x.testBit (key 256 i j) == ((i == u && j == v) || (i == v && j == u))

namespace Balance

private theorem mem {A : Array (ℕ × ℕ)} {a : Packet} (h : Link A a.src a.dst) :
    (a.src,a.dst) ∈ oriented A := by
  apply List.mem_flatMap.mpr
  rcases h with fwd | bwd
  · exact ⟨_,Array.mem_toList_iff.mpr fwd,List.mem_cons_self⟩
  · exact ⟨_,Array.mem_toList_iff.mpr bwd,List.mem_cons_of_mem _ List.mem_cons_self⟩

private theorem demand (c : State m) {a : Packet} (ha : a ∈ c.s) :
    (0,a.src,a.dst) ∈ pairs m :=
  List.mem_append_left _ (List.mem_map.mpr ⟨_,mem (c.hs a ha),rfl⟩)

private theorem transmitted (c : State m) {a : Packet} (ha : a ∈ c.p) :
    (256,a.src,a.dst) ∈ pairs m :=
  List.mem_append_right _ (List.mem_map.mpr ⟨_,mem (c.hp a ha),rfl⟩)

private theorem no_select {p : Tape} {P : Packet → Prop} (h : ∀ a ∈ p, ¬ P a) :
    see P p = [] ∧ ∀ H, total H P p = 0 := by
  induction p with
  | nil => simp [see,total]
  | cons a l ih =>
    have off := h a List.mem_cons_self
    obtain ⟨mask,zero⟩ := ih (fun b hb => h _ (List.mem_cons_of_mem _ hb))
    constructor
    · rw [see,if_neg off,mask,zero_join]
    · intro H
      simp only [total,List.map_cons,List.sum_cons,if_neg off,zero_add]
      exact zero H

private theorem same_charge (H : Rank) {p : Tape} {P Q : Packet → Prop}
    (h : ∀ a ∈ p, P a ↔ Q a) : total H P p = total H Q p := by
  unfold total
  apply congrArg List.sum
  exact List.map_congr_left (fun a ha => if_congr (h a ha) rfl rfl)

private theorem nonlocal_s (c : State m) : On (· ≠ ·) c.s := by
  intro a ha
  rcases c.hs a ha with fwd | bwd
  · exact ((c.valid.demands_iff _ _).mp fwd).1.ne
  · exact ((c.valid.demands_iff _ _).mp bwd).1.ne'

private theorem nonlocal_p (c : State m) : On (· ≠ ·) c.p := by
  intro a ha
  rcases c.hp a ha with fwd | bwd
  · exact ((c.valid.edges_iff _ _).mp fwd).1.ne
  · exact ((c.valid.edges_iff _ _).mp bwd).1.ne'

theorem independent (c : State m) (x : ℕ)
    (check : ((oriented m.edges).all fun e => !x.testBit (key 256 e.1 e.2)) = true) :
    c.h x = c.units x := by
  have off : ∀ a ∈ c.p, ¬ sel 256 x a := by
    intro a ha
    have h := List.all_eq_true.mp check _ (mem (c.hp a ha))
    simpa [sel] using h
  obtain ⟨mask,zero⟩ := no_select off
  rw [State.h,State.obs,State.units,mask,join_zero,zero,add_zero,c.run.ind]

theorem node (c : State m) (x y u : ℕ)
    (check : ((pairs m).all fun (b,i,j) =>
      if b = 0 then !x.testBit (key 0 i j) && (y.testBit (key 0 i j) == (i == u))
      else
        (x.testBit (key 256 i j) == (i == u || j == u)) &&
        (y.testBit (key 256 i j) == (j == u))) = true) :
    c.h x = c.units y := by
  have sources (a : Packet) (ha : a ∈ c.s) :
      (¬ sel 0 x a) ∧ (sel 0 y a ↔ a.src = u) := by
    have h := List.all_eq_true.mp check _ (demand c ha)
    simp [sel] at h ⊢
    exact ⟨h.1,by rw [h.2]; simp⟩
  have events (a : Packet) (ha : a ∈ c.p) :
      (sel 256 x a ↔ touches u a) ∧ (sel 256 y a ↔ a.dst = u) := by
    have h := List.all_eq_true.mp check _ (transmitted c ha)
    simp at h
    simp [sel,touches,h.1,h.2]
  have only := (no_select (P := sel 0 x) (fun a ha => (sources a ha).1)).1
  rw [State.h,State.obs,State.units,only,zero_join,
      PacketIO.see_eq (Q := touches u) (fun a ha => (events a ha).1),
      same_charge c.H (Q := fun a => a.src = u) (fun a ha => (sources a ha).2),
      same_charge c.H (Q := fun a => a.dst = u) (fun a ha => (events a ha).2)]
  exact PacketIO.node c.run c.fresh (nonlocal_s c) (nonlocal_p c) u

theorem edge (c : State m) (x u v : ℕ)
    (check : ((pairs m).all fun (b,i,j) =>
      if b = 0 then !x.testBit (key 0 i j)
      else x.testBit (key 256 i j) == ((i == u && j == v) || (i == v && j == u))) = true) :
    c.h x = c.units x := by
  have off : ∀ a ∈ c.s, ¬ sel 0 x a := by
    intro a ha
    have h := List.all_eq_true.mp check _ (demand c ha)
    simpa [sel] using h
  have events (a : Packet) (ha : a ∈ c.p) : sel 256 x a ↔ PacketIO.edge u v a := by
    have h := List.all_eq_true.mp check _ (transmitted c ha)
    simp at h
    simp [sel,PacketIO.edge,h]
  obtain ⟨mask,zero⟩ := no_select off
  rw [State.h,State.obs,State.units,mask,zero_join,zero,zero_add,
    PacketIO.see_eq events,same_charge c.H events]
  exact PacketIO.balance c.run c.fresh u v

end Balance

theorem State.balance (c : State m) {x y kind : ℕ} (ok : balanceOK m x y kind = true) :
    c.h x = c.units y := by
  unfold balanceOK at ok
  split at ok
  · obtain ⟨eq,h⟩ := (Bool.and_eq_true _ _).mp ok
    rw [← beq_iff_eq.mp eq]
    exact Balance.independent c x h
  · split at ok
    · exact Balance.node c x y (kind - 1) ok
    · obtain ⟨eq,h⟩ := (Bool.and_eq_true _ _).mp ok
      rw [← beq_iff_eq.mp eq]
      exact Balance.edge c x ((kind - 17) / 16) ((kind - 17) % 16) h

#print axioms State.balance
end PaperTools.Net.Gamma
