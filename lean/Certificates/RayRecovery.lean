import Certificates.RayInfo

/-!
# Certified cut closure

The table for a metric is checked once against its oriented source and
edge classes. Each proof path consists of indices into that table.
A step reveals every separated message if the entire boundary is known.
If the internal messages are known too, it also reveals internal traffic.
Unproductive steps are harmless. The requested target may be intermediate
between the initial mask and the closure proved by the path.
-/
noncomputable section
open scoped Classical
namespace PaperTools.Net.Ray
open NCC41.ZeroRecovery PacketIO
variable {m : NCC41.Metric}

structure CutMask where
  side : ℕ
  crossM : ℕ
  crossE : ℕ
  insideM : ℕ
  insideE : ℕ

def CutMask.check (k : CutMask) (m : NCC41.Metric) : Bool :=
  (pairs m).all fun (b,u,v) =>
    let j := key b u v
    let x := k.side.testBit u
    let y := k.side.testBit v
    let cr := x != y
    let int := x && y
    let src := b == 0
    (k.crossM.testBit j == (src && cr)) &&
    (k.crossE.testBit j == (!src && cr)) &&
    (k.insideM.testBit j == (src && int)) &&
    (k.insideE.testBit j == (!src && int))

def cutTableOK (m : NCC41.Metric) (cs : Array CutMask) := cs.all fun k => k.check m

def CutMask.step (k : CutMask) (x : ℕ) : ℕ :=
  if sub k.crossE x then
    if sub k.insideM x then x ||| k.crossM ||| k.insideE else x ||| k.crossM
  else x

def stepAt (cs : Array CutMask) (x i : ℕ) : ℕ :=
  match cs[i]? with
  | some k => k.step x
  | none => x

def recoverFast (cs : Array CutMask) (x y : ℕ) (path : List ℕ) :=
  sub x y && sub y (path.foldl (stepAt cs) x)

/-- Direct generator when the side sets are given instead of table indices. -/
def cutMask (m : NCC41.Metric) (U : ℕ) : CutMask :=
  let bits := fun b (P : ℕ → ℕ → Bool) (ps : Array (ℕ × ℕ)) =>
    (oriented ps).foldl (fun a e =>
      if P e.1 e.2 then a ||| (1 <<< key b e.1 e.2) else a) 0
  let cr := fun u v => U.testBit u != U.testBit v
  let int := fun u v => U.testBit u && U.testBit v
  ⟨U, bits 0 cr m.demands, bits 64 cr m.edges,
    bits 0 int m.demands, bits 64 int m.edges⟩

def recoverOK (m : NCC41.Metric) (x y : ℕ) (path : List ℕ) :=
  let cs := (path.map (cutMask m)).toArray
  cutTableOK m cs && recoverFast cs x y (List.range path.length)

namespace CutMask
variable {k : CutMask}

def U (k : CutMask) (x : ℕ) := k.side.testBit x = true

private theorem source (c : State m) (ok : k.check m = true) {a : Packet} (ha : a ∈ c.s) :
    (sel 0 k.crossM a ↔ cross k.U a) ∧ ¬ sel 0 k.crossE a ∧
    (sel 0 k.insideM a ↔ inside k.U a) ∧ ¬ sel 0 k.insideE a := by
  have h := List.all_eq_true.mp ok _ (source_mem c ha)
  simp only [Bool.and_eq_true,beq_iff_eq] at h
  unfold sel cross inside U
  rcases h with ⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩
  rw [h₁,h₂,h₃,h₄]
  cases k.side.testBit a.src <;> cases k.side.testBit a.dst <;> decide

private theorem wire (c : State m) (ok : k.check m = true) {a : Packet} (ha : a ∈ c.p) :
    ¬ sel 64 k.crossM a ∧ (sel 64 k.crossE a ↔ cross k.U a) ∧
    ¬ sel 64 k.insideM a ∧ (sel 64 k.insideE a ↔ inside k.U a) := by
  have h := List.all_eq_true.mp ok _ (wire_mem c ha)
  simp only [Bool.and_eq_true,beq_iff_eq] at h
  unfold sel cross inside U
  rcases h with ⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩
  rw [h₁,h₂,h₃,h₄]
  cases k.side.testBit a.src <;> cases k.side.testBit a.dst <;> decide

private theorem see_none {P : Packet → Prop} {l : Tape}
    (h : ∀ a ∈ l, ¬ P a) : see P l = [] := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [see,if_neg (h _ List.mem_cons_self),zero_join]
    exact ih (fun _ h' => h _ (List.mem_cons_of_mem a h'))

theorem masks (c : State m) (ok : k.check m = true) :
    c.obs k.crossM = see (cross k.U) c.s ∧
    c.obs k.crossE = see (cross k.U) c.p ∧
    c.obs k.insideM = see (inside k.U) c.s ∧
    c.obs k.insideE = see (inside k.U) c.p := by
  unfold State.obs
  rw [see_none (fun _ h => (wire c ok h).1),join_zero,
    see_none (fun _ h => (source c ok h).2.1),zero_join,
    see_none (fun _ h => (wire c ok h).2.2.1),join_zero,
    see_none (fun _ h => (source c ok h).2.2.2),zero_join]
  exact ⟨see_eq (fun _ h => (source c ok h).1),
    see_eq (fun _ h => (wire c ok h).2.1),
    see_eq (fun _ h => (source c ok h).2.2.1),
    see_eq (fun _ h => (wire c ok h).2.2.2)⟩

theorem sound (c : State m) (ok : k.check m = true) (x : ℕ) :
    Knows c.H (c.obs x) (c.obs (k.step x)) := by
  have self : Knows c.H (c.obs x) (c.obs x) := congrArg c.H (join_self _)
  unfold step
  split
  · rename_i exterior
    obtain ⟨cm,ce,im,ie⟩ := masks c ok
    have knows := c.obs_sub exterior
    rw [ce] at knows
    have sources := composeRecovery c.run.laws knows (cut c.run k.U)
    have first : Knows c.H (c.obs x) (c.obs (x ||| k.crossM)) := by
      rw [c.obs_or,cm]
      exact joinRecovery c.run.laws self sources
    split
    · rename_i interior
      have more := c.obs_sub interior
      rw [im] at more
      rw [c.obs_or,ie]
      exact joinRecovery c.run.laws first
        (composeRecovery c.run.laws (joinRecovery c.run.laws knows more) (internal c.run k.U))
    · exact first
  · exact self

end CutMask

namespace State

variable (c : State m) {cs : Array CutMask}

theorem closure (ok : cutTableOK m cs = true) (x : ℕ) (path : List ℕ) :
    Knows c.H (c.obs x) (c.obs (path.foldl (stepAt cs) x)) := by
  induction path generalizing x with
  | nil => exact congrArg c.H (join_self _)
  | cons i path ih =>
    rw [List.foldl_cons]
    apply composeRecovery c.run.laws _ (ih _)
    unfold stepAt
    split
    · rename_i k eq
      obtain ⟨hi,rfl⟩ := Array.getElem?_eq_some_iff.mp eq
      exact CutMask.sound c (Array.all_eq_true.mp ok _ hi) _
    · exact congrArg c.H (join_self _)

theorem recoverFast {x y : ℕ} {path : List ℕ} (ok : cutTableOK m cs = true)
    (h : Ray.recoverFast cs x y path = true) : c.h x = c.h y := by
  obtain ⟨hx,hy⟩ := Bool.and_eq_true_iff.mp h
  have fwd := composeRecovery c.run.laws (c.closure ok x path) (c.obs_sub hy)
  have bwd := c.obs_sub hx
  rw [join_comm] at fwd
  exact fwd.symm.trans bwd

theorem recover {x y : ℕ} {path : List ℕ} (h : recoverOK m x y path = true) :
    c.h x = c.h y := by
  obtain ⟨ok,steps⟩ := Bool.and_eq_true_iff.mp h
  exact c.recoverFast ok steps

end State
end PaperTools.Net.Ray
