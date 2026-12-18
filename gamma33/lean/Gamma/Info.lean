import Gamma.State

/-!
Entropy rows indexed by two 256-bit blocks. A bit denotes an oriented
source class or an oriented transmission class, including all packets
of that class in the trace. The finite row check never inspects a code.
-/
noncomputable section
open scoped Classical
namespace PaperTools.Net.Gamma
open NCC41.ZeroRecovery PacketIO
variable {m : NCC41.Metric}

theorem oriented_mem {ps : Array (ℕ × ℕ)} {u v : ℕ}
    (h : NCC41.Metric.Link ps u v) : (u,v) ∈ oriented ps := by
  apply List.mem_flatMap.mpr
  rcases h with h|h
  · exact ⟨(u,v),Array.mem_toList_iff.mpr h,List.mem_cons_self⟩
  · exact ⟨(v,u),Array.mem_toList_iff.mpr h,List.mem_cons_of_mem _ List.mem_cons_self⟩

theorem source_mem (c : State m) {a : Packet} (ha : a ∈ c.s) :
    (0,a.src,a.dst) ∈ pairs m :=
  List.mem_append_left _ (List.mem_map_of_mem
    (f := fun e : ℕ × ℕ => (0,e.1,e.2)) (oriented_mem (c.hs a ha)))

theorem wire_mem (c : State m) {a : Packet} (ha : a ∈ c.p) :
    (256,a.src,a.dst) ∈ pairs m :=
  List.mem_append_right _ (List.mem_map_of_mem
    (f := fun e : ℕ × ℕ => (256,e.1,e.2)) (oriented_mem (c.hp a ha)))

theorem see_or (b x y : ℕ) (p : Tape) :
    see (sel b (x ||| y)) p = join (see (sel b x) p) (see (sel b y) p) := by
  rw [see_union]
  apply see_eq
  intro a _
  simp only [sel,Nat.testBit_or,Bool.or_eq_true]

theorem State.obs_or (c : State m) (x y : ℕ) :
    c.obs (x ||| y) = join (c.obs x) (c.obs y) := by
  unfold obs
  rw [see_or,see_or]
  rw [← join_assoc,join_swap (see (sel 0 x) c.s) (see (sel 0 y) c.s),join_assoc]

theorem State.obs_sub (c : State m) {x y : ℕ} (h : sub x y = true) :
    Knows c.H (c.obs y) (c.obs x) := by
  have eq : x &&& y = x := beq_iff_eq.mp h
  have union_eq : y ||| x = y := by
    apply Nat.eq_of_testBit_eq
    intro i
    have subbit := congrArg (fun n => Nat.testBit n i) eq
    simp only [Nat.testBit_and] at subbit
    rw [Nat.testBit_or]
    cases h₁ : x.testBit i <;> cases h₂ : y.testBit i <;> simp_all
  unfold Knows
  rw [← c.obs_or,union_eq]

theorem see_zero (b : ℕ) (p : Tape) : see (sel b 0) p = [] := by
  induction p with
  | nil => rfl
  | cons a l ih => simp [see,sel,ih,zero_join]

theorem State.obs_zero (c : State m) : c.obs 0 = [] := by
  rw [obs,see_zero,see_zero,zero_join]

theorem State.h_zero (c : State m) : c.h 0 = 0 := by
  rw [h,c.obs_zero,c.run.laws.zero]

theorem State.cmi (c : State m) (x y z : ℕ) :
    c.h (x ||| z) + c.h (y ||| z) ≥ c.h z + c.h (x ||| y ||| z) := by
  have d := c.run.laws.diminish (c.obs x) (c.obs z) (c.obs y)
  unfold NCC41.ZeroRecovery.cond at d
  rw [join_comm (c.obs z) (c.obs y),join_comm _ (c.obs x),join_comm (c.obs z) (c.obs x)] at d
  unfold h
  simp only [c.obs_or,join_assoc]
  linarith only [d]

end PaperTools.Net.Gamma
