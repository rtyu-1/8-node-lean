import Simulation.CapacityLimit
import Contraction.Geometry

/-! # Polymatroidal codes on the quotient graph -/
noncomputable section
namespace PaperTools
open NCC41.ZeroRecovery NCC41.Paper NCC41.Paper.Bound NCC41.Paper.Constructive
open Diagram
namespace ChildModel

def byBlock (g : Diagram) (a : Child ℝ) (b : Nat) : Bits :=
  fun i => decide (a.block (node (g.src i)) = b)

def view (g : Diagram) (a : Child ℝ) (m : Nat → Mask) (t b : Nat) :=
  join (g.tape (a.boundary b) (earlier t)) (Data.collect m (byBlock g a b) g.ids)

def row (g : Diagram) (a : Child ℝ) (m : Nat → Mask) (H : Mask → ℝ) (d t : Nat) : ℝ :=
  NCC41.ZeroRecovery.cond H (g.payload t) (view g a m t (a.block (node (g.target d))))

def load (g : Diagram) (a : Child ℝ) (m : Nat → Mask) (H : Mask → ℝ) (d : Nat) : ℝ :=
  ((Data.directions g.dir d g.events).map (row g a m H d)).sum

structure Code (g : Diagram) (a : Child ℝ) (m : Nat → Mask) (H : Mask → ℝ)
    (r : Nat → ℝ) : Prop where
  laws : Laws H
  independent : ∀ B, H (Data.collect m B g.ids) = bill g.ids (flag B) r
  encoder : ∀ d ∈ a.dirs, ∀ t ∈ Data.directions g.dir d g.events,
    let z := view g a m t (a.block (node (g.sender d)))
    H (join z (g.payload t)) = H z
  decoder : ∀ i ∈ g.ids,
    let z := view g a m g.length (a.block (node (g.dst i)))
    H (join z (m i)) = H z

end ChildModel

/-- A lower bound for all Shannon codes on the child graph. -/
def ShannonLower (base : Diagram) (a : Child ℝ) : Prop :=
  ∀ g, Pairing.SameGraph base g → ∀ m H r, ChildModel.Code g a m H r →
    bill g.ids a.coeff r ≤ bill a.dirs a.price (ChildModel.load g a m H)

namespace Projection

def retained (K L : Bits) (f : Nat → Mask) (i : Nat) : Mask :=
  if !K i && L i then f i else []

def unionBits (K L B : Bits) : Bits := fun i => K i || (B i && L i)

theorem collectUnion (f : Nat → Mask) (K L B : Bits) (I : List Nat) :
    join (Data.collect f K I) (Data.collect (retained K L f) B I) =
      Data.collect f (unionBits K L B) I := by
  induction I with
  | nil => rfl
  | cons i I ih =>
    rw [Data.collect,Data.collect,Data.collect,maskSwap,ih]
    unfold retained unionBits
    cases K i <;> cases L i <;> cases B i <;> simp [join_self, join_zero, zero_join]

theorem collectSub (f : Nat → Mask) (K L : Bits) (I : List Nat)
    (h : ∀ i ∈ I, K i = true → L i = true) :
    join (Data.collect f L I) (Data.collect f K I) = Data.collect f L I := by
  induction I with
  | nil => rfl
  | cons i I ih =>
    have hh := h i List.mem_cons_self
    rw [Data.collect,Data.collect,maskSwap,ih (fun j hj => h j (List.mem_cons_of_mem _ hj))]
    cases hk : K i
    · rw [if_neg (by decide : false ≠ true), join_zero]
    · rw [if_pos (hh hk),if_pos rfl,join_self]

theorem selectedSub (f : Nat → Mask) (K L B : Bits) (I : List Nat) :
    join (Data.collect f L I) (Data.collect (retained K L f) B I) = Data.collect f L I := by
  induction I with
  | nil => rfl
  | cons i I ih =>
    rw [Data.collect, Data.collect, maskSwap, ih]
    unfold retained
    cases K i <;> cases L i <;> cases B i <;> simp [join_self,join_zero]

theorem source_cost (I : List Nat) (K L B : Bits) (r : Nat → ℝ)
    (h : ∀ i ∈ I, K i = true → L i = true) :
    bill I (flag (unionBits K L B)) r - bill I (flag K) r =
      bill I (flag B) (selected K L r) := by
  induction I with
  | nil => simp [bill]
  | cons i I ih =>
    have hi := h i List.mem_cons_self
    have tail := ih (fun j hj => h j (List.mem_cons_of_mem _ hj))
    have head : flag (unionBits K L B) i * r i - flag K i * r i =
        flag B i * selected K L r i := by
      unfold selected changeBy flag unionBits bitVal
      cases hk : K i <;> cases hl : L i <;> cases hb : B i <;> simp_all
    simp only [bill,List.map_cons,List.sum_cons] at tail ⊢
    linarith only [head,tail]

theorem addPublic (g : Diagram) (a : Child ℝ) (K L : Bits) (t b : Nat)
    (h : ∀ i ∈ g.ids, K i = true → L i = true) :
    join (Data.collect g.value K g.ids) (ChildModel.view g a (retained K L g.value) t b) =
    join (g.tape (a.boundary b) (earlier t))
      (Data.collect g.value (fun i => if a.block (node (g.src i)) = b then L i else K i) g.ids) := by
  unfold ChildModel.view
  rw [← join_assoc, join_comm (Data.collect _ _ _) _, join_assoc, collectUnion]
  congr 1
  generalize g.ids = I at *
  induction I with
  | nil => rfl
  | cons i I ih =>
    have he : unionBits K L (ChildModel.byBlock g a b) i =
        (if a.block (node (g.src i)) = b then L i else K i) := by
      have hi := h i List.mem_cons_self
      unfold unionBits ChildModel.byBlock
      by_cases hh : a.block (node (g.src i)) = b <;> cases hk : K i <;> cases hl : L i <;> simp_all
    rw [Data.collect,Data.collect,he,ih (fun j hj => h j (List.mem_cons_of_mem _ hj))]

end Projection
end PaperTools
