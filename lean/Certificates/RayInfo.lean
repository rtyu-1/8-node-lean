import Certificates.RayState
import Metrics.PacketRecords

/-!
Entropy rows indexed by two 64-bit blocks. A bit denotes an oriented
source class or an oriented transmission class, including all packets
of that class in the trace. The finite row check never inspects a code.
-/
noncomputable section
open scoped Classical
namespace PaperTools.Net.Ray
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
    (64,a.src,a.dst) ∈ pairs m :=
  List.mem_append_right _ (List.mem_map_of_mem
    (f := fun e : ℕ × ℕ => (64,e.1,e.2)) (oriented_mem (c.hp a ha)))

theorem ends (c : State m) {a : Packet} (ha : a ∈ c.p) :
    a.src < m.n ∧ a.dst < m.n ∧ a.src ≠ a.dst := by
  rcases c.hp a ha with h|h
  · obtain ⟨lt,hi,_⟩ := (c.valid.edges_iff _ _).mp h
    exact ⟨lt.trans hi,hi,lt.ne⟩
  · obtain ⟨lt,hi,_⟩ := (c.valid.edges_iff _ _).mp h
    exact ⟨hi,lt.trans hi,lt.ne.symm⟩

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

theorem State.obs_list (c : State m) (xs : List ℕ) :
    c.obs (xs.foldr (· ||| ·) 0) = union (xs.map c.obs) := by
  induction xs with
  | nil => exact c.obs_zero
  | cons x xs ih => rw [List.foldr_cons,c.obs_or,ih,List.map_cons,union]

theorem union_has {H' : Rank} (law : Laws H') {x : Mask} {l : List Mask} (mem : x ∈ l) :
    Knows H' (union l) x := by
  induction mem with
  | head => exact left H' _ _
  | tail a _ ih => exact composeRecovery law (right H' a _) ih

theorem index_map (xs : List ℕ) :
    (List.range xs.length).map (fun u => xs.getD u 0) = xs := by
  apply List.ext_getElem
  · simp
  intro i _ hi
  simp [List.getD, List.getElem?_eq_getElem hi]

/-- A selected communication class must be present in both endpoint
observations. Selecting any active source class is rejected. -/
def available (m : NCC41.Metric) (xs : List ℕ) (q : ℕ) : Bool :=
  xs.length == m.n && (pairs m).all (fun (b,u,v) =>
    !(q.testBit (key b u v)) ||
      (b == 64 && ((xs.getD u 0).testBit (key b u v)) &&
       ((xs.getD v 0).testBit (key b u v))))

theorem State.records (c : State m) (xs : List ℕ) (q : ℕ)
    (check : available m xs q = true) :
    (xs.map c.h).sum ≥ c.h (xs.foldr (· ||| ·) 0) + c.units q := by
  obtain ⟨len,chk⟩ := Bool.and_eq_true_iff.mp check
  have len' : xs.length = m.n := beq_iff_eq.mp len
  have none (a : Packet) (ha : a ∈ c.s) : ¬ sel 0 q a := by
    have h := List.all_eq_true.mp chk _ (source_mem c ha)
    simpa [sel] using h
  have noSource : total c.H (sel 0 q) c.s = 0 := by
    unfold total
    rw [List.map_congr_left (g := fun _ => (0 : ℝ))
      (fun a ha => if_neg (none a ha))]
    simp
  let X := fun u => c.obs (xs.getD u 0)
  have support : ∀ a ∈ c.p, sel 64 q a → a.src ∈ Finset.range m.n ∧
      a.dst ∈ Finset.range m.n ∧ Knows c.H (X a.src) a.msg ∧ Knows c.H (X a.dst) a.msg := by
    intro a ha selA
    have hit := List.all_eq_true.mp chk _ (wire_mem c ha)
    have both : sel 64 (xs.getD a.src 0) a ∧ sel 64 (xs.getD a.dst 0) a := by
      unfold sel at *
      simpa [selA] using hit
    have e := ends c ha
    exact ⟨Finset.mem_range.mpr e.1,Finset.mem_range.mpr e.2.1,
      composeRecovery c.run.laws (right c.H _ _) (self_mem c.H ha both.1),
      composeRecovery c.run.laws (right c.H _ _) (self_mem c.H ha both.2)⟩
  have all : Knows c.H (union ((Finset.range m.n).toList.map X))
      (c.obs (xs.foldr (· ||| ·) 0)) := by
    rw [c.obs_list]
    apply recoverAll c.run.laws
    intro y hy
    apply union_has c.run.laws
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hy
    rw [← index_map xs] at hq
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hq
    apply List.mem_map_of_mem (f := X)
    rw [Finset.mem_toList,Finset.mem_range,← len']
    exact List.mem_range.mp hi
  have bound := PacketIO.records c.run c.fresh (fun _ h => (ends c h).2.2)
    _ X _ _ all support
  rw [← List.toFinset_range, List.sum_toFinset _ List.nodup_range] at bound
  have eq : (List.range m.n).map (fun u => c.H (X u)) = xs.map c.h := by
    rw [← len']
    exact (List.map_map (f := fun u => xs.getD u 0) (g := c.h)).symm.trans
      (congrArg (List.map c.h) (index_map xs))
  rw [eq] at bound
  rw [units,noSource,zero_add]
  exact bound

end PaperTools.Net.Ray
