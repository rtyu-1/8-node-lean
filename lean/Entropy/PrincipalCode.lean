import Entropy.Principal
import Contraction.Child
import Entropy.NoiseBudget

/-!
# Reducing the receiver's innovation price to ordinary symbol entropy

The old and new histories have the same numbering. At each step, every
incident block can reconstruct the old symbol from the new history. For
the sender this follows from causal encoding. For the receiver it follows
from the principal extension for that symbol and its actual side information.
-/
noncomputable section
namespace PaperTools
open NCC41.ZeroRecovery NCC41.Paper NCC41.Paper.Bound NCC41.Paper.Constructive
open Diagram ChildModel

def symbolLoad (g : Diagram) (H : Mask → ℝ) (d : Nat) : ℝ :=
  ((Data.directions g.dir d g.events).map fun t => H (g.payload t)).sum

/-- Ordinary costs charge the whole entropy of each transmitted symbol. -/
def SymbolLower (base : Diagram) (a : Child ℝ) : Prop :=
  ∀ g, Pairing.SameGraph base g → ∀ m H r, ChildModel.Code g a m H r →
    bill g.ids a.coeff r ≤ bill a.dirs a.price (symbolLoad g H)

namespace Recode

variable {g : Diagram} {a : Child ℝ} {m : Nat → Mask} {H : Mask → ℝ} {r : Nat → ℝ}

def budget (g : Diagram) (a : Child ℝ) (m : Nat → Mask) (H : Mask → ℝ) (t : Nat) :=
  row g a m H (g.dir t) t

theorem budget_nonneg (code : Code g a m H r) (t : Nat) :
    0 ≤ budget g a m H t := sub_nonneg.mpr (code.laws.mono _ _)

/-- A package of facts about an extension of the old ground set.
A concrete package is constructed in this file for every code. -/
structure Extension (g : Diagram) (a : Child ℝ) (m : Nat → Mask) (H : Mask → ℝ) where
  E : Mask → ℝ
  emb : Mask → Mask
  symb : Nat → Mask
  laws : Laws E
  empty : emb [] = []
  union : ∀ x y, emb (join x y) = join (emb x) (emb y)
  keep : ∀ x, E (emb x) = H x
  cost : ∀ t < g.length, E (symb t) ≤ budget g a m H t
  enc : ∀ t < g.length, E (join (emb (g.payload t)) (symb t)) = E (emb (g.payload t))
  dec : ∀ t < g.length,
    let z := emb (view g a m t (a.block (node (g.target (g.dir t)))))
    E (join (join z (symb t)) (emb (g.payload t))) = E (join z (symb t))

namespace Extension
variable (e : Extension g a m H)

def net : Diagram := {g with payload := e.symb}
def msg (i : Nat) := e.emb (m i)

theorem copy {x y : Mask} (h : H (join x y) = H x) :
    e.E (join (e.emb x) (e.emb y)) = e.E (e.emb x) := by
  rw [← e.union,e.keep,e.keep,h]

theorem collect (B : Bits) (I : List Nat) :
    Data.collect e.msg B I = e.emb (Data.collect m B I) := by
  induction I with
  | nil => exact e.empty.symm
  | cons i I ih =>
    rw [Data.collect,Data.collect,e.union,ih]
    cases B i with
    | true => rfl
    | false => simp [e.empty]

theorem view_step (g : Diagram) (a : Child ℝ) (m : Nat → Mask) (t b : Nat) :
    view g a m (t+1) b =
      if g.dir t ∈ a.boundary b then join (view g a m t b) (g.payload t)
        else view g a m t b := by
  have eq : earlier (t+1) = t :: earlier t := by
    simp only [earlier,List.range_succ,List.reverse_append,List.reverse_singleton,
      List.singleton_append]
  unfold view
  rw [eq,tape]
  split
  · exact join_swap _ _ _
  · rfl

/-- Every new prefix determines the old prefix at every vertex, with
the original sources at that vertex. -/
theorem prefix_recovery (geo : Geometry g a) (old : Code g a m H r)
    (n : Nat) (hn : n ≤ g.length) (b : Nat) :
    e.E (join (view e.net a e.msg n b) (e.emb (view g a m n b))) =
      e.E (view e.net a e.msg n b) := by
  induction n with
  | zero =>
    have same : view e.net a e.msg 0 b = e.emb (view g a m 0 b) := by
      unfold view
      change join [] (Data.collect e.msg (byBlock g a b) g.ids) =
        e.emb (join [] (Data.collect m (byBlock g a b) g.ids))
      rw [zero_join,zero_join,e.collect]
    rw [same,join_self]
  | succ t ih =>
    have ht : t < g.length := hn
    have prev := ih (Nat.le_of_lt ht)
    rw [view_step,view_step]
    change e.E (join (if g.dir t ∈ a.boundary b then
        join (view e.net a e.msg t b) (e.symb t) else view e.net a e.msg t b)
        (e.emb _)) = e.E (if g.dir t ∈ a.boundary b then
        join (view e.net a e.msg t b) (e.symb t) else view e.net a e.msg t b)
    by_cases hb : g.dir t ∈ a.boundary b
    · simp only [if_pos hb,e.union]
      have prior := extend e.laws prev (e.symb t)
      apply joinRecovery e.laws prior
      obtain ⟨hd,hs|hr⟩ := (geo.boundary _ _).mp hb
      · subst b
        have sends := old.encoder (g.dir t) hd t (NoiseBudget.mem_directions_iff.mpr ⟨ht,rfl⟩)
        exact composeRecovery e.laws prior (e.copy sends)
      · have fixed : a.block (node (g.target (g.dir t))) = b := by
          rw [target,if_pos (g.used _ ht),hr]
        have received := e.dec t ht
        dsimp only at received
        rw [fixed] at received
        apply composeRecovery e.laws _ received
        apply joinRecovery e.laws prior
        exact congrArg e.E (by rw [join_assoc,join_self])
    · simp only [if_neg hb]
      exact prev

theorem code (geo : Geometry g a) (old : Code g a m H r) :
    Code e.net a e.msg e.E r where
  laws := e.laws
  independent := by
    intro B
    rw [e.collect,e.keep]
    exact old.independent B
  encoder := by
    intro d hd t ht
    have earlierTime := (NoiseBudget.mem_directions (g := g) ht).1
    have prev := e.prefix_recovery geo old t (Nat.le_of_lt earlierTime)
      (a.block (node (g.sender d)))
    exact composeRecovery e.laws (composeRecovery e.laws prev
      (e.copy (old.encoder d hd t ht))) (e.enc t earlierTime)
  decoder := by
    intro i hi
    have prev := e.prefix_recovery geo old g.length le_rfl (a.block (node (g.dst i)))
    exact composeRecovery e.laws prev (e.copy (old.decoder i hi))

/-- Link costs decrease separately, before multiplying by their prices. -/
theorem per_direction (d : Nat) :
    symbolLoad e.net e.E d ≤ load g a m H d := by
  let ts := Data.directions g.dir d g.events
  have aux (I : List Nat) (sub : I ⊆ ts) :
      (I.map (fun t => e.E (e.symb t))).sum ≤ (I.map (row g a m H d)).sum := by
    induction I with
    | nil => exact le_rfl
    | cons t I ih =>
      obtain ⟨ht,eq⟩ := NoiseBudget.mem_directions (g := g) (d := d)
        (sub List.mem_cons_self)
      simp only [List.map_cons,List.sum_cons]
      apply add_le_add _ (ih (fun _ he => sub (List.mem_cons_of_mem _ he)))
      have bound := e.cost t ht
      unfold budget at bound
      rw [eq] at bound
      exact bound
  exact aux ts (fun _ h => h)

theorem total_cost (prices : ∀ d ∈ a.dirs, 0 ≤ a.price d) :
    bill a.dirs a.price (symbolLoad e.net e.E) ≤ bill a.dirs a.price (load g a m H) := by
  generalize a.dirs = I at prices ⊢
  induction I with
  | nil => exact le_rfl
  | cons d I ih =>
    simp only [bill,List.map_cons,List.sum_cons]
    exact add_le_add (mul_le_mul_of_nonneg_left (e.per_direction d)
      (prices d List.mem_cons_self)) (ih (fun k hk => prices k (List.mem_cons_of_mem _ hk)))

end Extension

end Recode

#print axioms Recode.Extension.code
#print axioms Recode.Extension.total_cost

variable {base : Diagram} {a : Child ℝ}

/-- The reverse implication is subadditivity, with no change of code. -/
theorem ShannonLower.symbol (lower : ShannonLower base a)
    (prices : ∀ d ∈ a.dirs, 0 ≤ a.price d) : SymbolLower base a := by
  intro g sg m H r code
  apply le_trans (lower g sg m H r code)
  have step (d t : Nat) : row g a m H d t ≤ H (g.payload t) := by
    have dec := code.laws.diminish (g.payload t) []
      (view g a m t (a.block (node (g.target d))))
    rw [zero_join] at dec
    unfold NCC41.ZeroRecovery.cond at dec
    rw [code.laws.zero,zero_join,sub_zero] at dec
    exact dec
  have dir (d : Nat) : load g a m H d ≤ symbolLoad g H d := by
    unfold load symbolLoad
    induction Data.directions g.dir d g.events with
    | nil => exact le_rfl
    | cons t ts ih =>
      simp only [List.map_cons,List.sum_cons]
      exact add_le_add (step d t) ih
  generalize a.dirs = I at prices ⊢
  induction I with
  | nil => exact le_rfl
  | cons d I ih =>
    simp only [bill,List.map_cons,List.sum_cons]
    exact add_le_add (mul_le_mul_of_nonneg_left (dir d)
      (prices d List.mem_cons_self)) (ih (fun k hk => prices k (List.mem_cons_of_mem _ hk)))


/-- Choose the price of a new token as the old symbol's conditional
entropy given the receiver's old view. The principal rank realizes all
of these extensions at once. -/
def Recode.extension {g : Diagram} {m : Nat → Mask} {H : Mask → ℝ} {r : Nat → ℝ}
    (code : Code g a m H r) : Recode.Extension g a m H where
  E := Principal.extendH H g.payload (Recode.budget g a m H) g.length
  emb := Principal.pad g.length
  symb := Principal.token
  laws := Principal.laws code.laws (Recode.budget_nonneg code) g.payload g.length
  empty := Principal.pad_nil _
  union := Principal.pad_join _
  keep := Principal.pad_H _ _ _ _
  cost := fun _ ht => Principal.cheap code.laws _ _ ht
  enc := fun _ ht => Principal.encode code.laws (Recode.budget_nonneg code) _ ht
  dec := fun _ ht => Principal.decode (Y := g.payload) code.laws
    (Recode.budget_nonneg code) ht rfl

/-- A child lower bound charging transmitted symbols at full entropy
also holds at the receiver's conditional price, for polymatroidal codes. -/
theorem SymbolLower.shannon (lower : SymbolLower base a) (geo : Geometry base a)
    (prices : ∀ d ∈ a.dirs, 0 ≤ a.price d) : ShannonLower base a := by
  intro g sg m H r code
  have geo' : Geometry g a := {
    unique := geo.unique
    directions := by simpa only [sg.arcs,sg.sender,sg.receiver] using geo.directions
    boundary := by simpa only [sg.sender,sg.receiver] using geo.boundary
    source := by simpa only [sg.ids,sg.sender,sg.src] using geo.source
  }
  let e := Recode.extension code
  have same : Pairing.SameGraph base e.net :=
    ⟨sg.ids,sg.arcs,sg.src,sg.dst,sg.sender,sg.receiver⟩
  exact le_trans (lower _ same _ _ _ (e.code geo' code)) (e.total_cost prices)

theorem symbol_iff_shannon (geo : Geometry base a)
    (prices : ∀ d ∈ a.dirs, 0 ≤ a.price d) :
    SymbolLower base a ↔ ShannonLower base a :=
  ⟨fun h => h.shannon geo prices,fun h => h.symbol prices⟩

#print axioms Recode.extension
#print axioms SymbolLower.shannon
#print axioms symbol_iff_shannon

end PaperTools
