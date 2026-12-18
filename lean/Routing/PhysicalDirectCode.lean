import Routing.Physical

/-!
# Turning a finite path allocation into local functions

A session letter is a tuple of subwords, indexed by the possible path
edge sets. Only one subword is sent at each scheduled event. A slot
with zero allocated bits has a singleton alphabet, so the decoder does
not need to receive anything in that slot. Its endpoints coincide.
-/

noncomputable section
open scoped Classical
open Finset
namespace PaperTools.Flow.Physical.Split
open Pairing Merger

variable {E V : Type} [Fintype E] (base : Diagram)

/-- Every pair (session, path index) occurs once in this schedule. -/
def agenda (E : Type) [Fintype E] : List (ℕ × Finset E) :=
  base.ids.flatMap fun i => (univ : Finset (Finset E)).toList.map (Prod.mk i)

def idx (E : Type) [Fintype E] (t : ℕ) : ℕ × Finset E :=
  (agenda base E)[t]?.getD (0,∅)

theorem idx_eq (t : ℕ) (ht : t < (agenda base E).length) :
    idx base E t = (agenda base E)[t] := by
  rw [idx,List.getElem?_eq_getElem ht]
  rfl

theorem index_session (t : ℕ) (ht : t < (agenda base E).length) :
    (idx base E t).1 ∈ base.ids := by
  have mem : idx base E t ∈ agenda base E := by rw [idx_eq base t ht]; exact List.getElem_mem ht
  obtain ⟨i,hi,part⟩ := List.mem_flatMap.mp mem
  obtain ⟨P,_,eq⟩ := List.mem_map.mp part
  rw [← eq]
  exact hi

theorem index_exists (i : ℕ) (hi : i ∈ base.ids) (P : Finset E) :
    ∃ t < (agenda base E).length, idx base E t = (i,P) := by
  have mem : (i,P) ∈ agenda base E := List.mem_flatMap.mpr
    ⟨i,hi,List.mem_map.mpr ⟨P,Finset.mem_toList.mpr (Finset.mem_univ _),rfl⟩⟩
  obtain ⟨t,ht,eq⟩ := List.mem_iff_getElem.mp mem
  exact ⟨t,ht,(idx_eq base t ht).trans eq⟩

theorem enumerate (E : Type) [Fintype E] :
    (List.range (agenda base E).length).map (idx base E) = agenda base E := by
  apply List.ext_getElem
  · simp
  · intro i _ hi
    simp [idx_eq base i hi]

private theorem collapse (f : ℕ × Finset E → ℝ) (l : List ℕ) :
    ((l.flatMap fun i => (univ : Finset (Finset E)).toList.map (Prod.mk i)).map f).sum =
      (l.map fun i => ∑ P, f (i,P)).sum := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [List.flatMap_cons,List.map_append,List.sum_append,ih,List.map_map,
      List.map_cons,List.sum_cons,← List.sum_toFinset _ (Finset.nodup_toList _),
      Finset.toList_toFinset]
    rfl

variable (m : ℕ → Finset E → ℕ)

def target (j : ℕ × Finset E) : ℕ :=
  if m j.1 j.2 = 0 then base.src j.1 else base.dst j.1

def net : Diagram where
  ids := base.ids
  ids_unique := base.ids_unique
  src := base.src
  dst := base.dst
  length := (agenda base E).length
  arcs := List.range (agenda base E).length
  dir := id
  used := fun _ h => List.mem_range.mpr h
  sender := fun t => base.src (idx base E t).1
  receiver := fun t => target base m (idx base E t)
  value := fun _ => []
  payload := fun _ => []

theorem location {φ : ℕ → V} {S : Finset ℕ} (place : Placement S φ base) :
    Located (net base m) S where
  ids := place.terminals
  arcs := by
    intro t ht
    have h := place.terminals _ (index_session base (E := E) t (List.mem_range.mp ht))
    refine ⟨h.1,?_⟩
    change target base m (idx base E t) ∈ S
    rw [target]
    split
    · exact h.1
    · exact h.2

theorem sum_times (f : ℕ × Finset E → ℝ) :
    ((net base m).events.map fun t => f (idx base E t)).sum =
      ∑ i : base.ids.toFinset, ∑ P, f (i.val,P) := by
  change (((List.range (agenda base E).length).reverse).map (f ∘ idx base E)).sum = _
  rw [List.map_reverse,List.sum_reverse,← List.map_map,enumerate,
    list_sum base.ids base.ids_unique (fun i => ∑ P, f (i,P))]
  exact collapse f base.ids

abbrev Piece (i : ℕ) (P : Finset E) := Fin (2 ^ m i P)
abbrev Word (i : ℕ) := (P : Finset E) → Piece m i P

def size (i : ℕ) := Fintype.card (Word m i)
def width (t : ℕ) := 2 ^ m (idx base E t).1 (idx base E t).2

theorem size_pos (i : ℕ) : 0 < size m i := Fintype.card_pos

theorem log_bits (k : ℕ) : Real.log ((2 ^ k : ℕ) : ℝ) / Real.log 2 = (k : ℝ) := by
  have pos := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  rw [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow,mul_div_cancel_right₀ _ pos.ne']

theorem size_sum (i : ℕ) :
    Real.log (size m i) / Real.log 2 = ∑ P, (m i P : ℝ) := by
  rw [size,Fintype.card_pi]
  simp only [Piece,Fintype.card_fin]
  rw [prod_pow_eq_pow_sum,log_bits,Nat.cast_sum]

def unpack (i : ℕ) : Fin (size m i) ≃ Word m i := (Fintype.equivFin _).symm

def part (i : ℕ) (x : Inputs base (size m)) : Word m i :=
  if h : i ∈ base.ids.toFinset then unpack m i (x ⟨i,h⟩)
  else fun _ => 0

def letter (t : ℕ) (x : Inputs base (size m)) : Fin (width base m t) :=
  part base m (idx base E t).1 x (idx base E t).2

theorem protocol : Protocol (net base m) (size m) (width base m) (letter base m) where
  send := by
    intro t ht x y sources _
    have mem : (idx base E t).1 ∈ base.ids.toFinset :=
      List.mem_toFinset.mpr (index_session base t ht)
    have eq := sources ⟨_,mem⟩ rfl
    unfold letter part
    rw [dif_pos mem,dif_pos mem,eq]
  read := by
    intro i x y _ recv
    have hi : i.val ∈ base.ids.toFinset := i.property
    apply (unpack m i.val).injective
    funext P
    by_cases zero : m i.val P = 0
    · apply Fin.ext
      have left := ((unpack m i.val (x i)) P).isLt
      have right := ((unpack m i.val (y i)) P).isLt
      change _ < 2 ^ m i.val P at left right
      have one : (2 : ℕ) ^ m i.val P = 1 := by rw [zero,pow_zero]
      have lo := left.trans_eq one
      have ro := right.trans_eq one
      omega
    obtain ⟨t,ht,eq⟩ := index_exists base i.val (List.mem_toFinset.mp hi) P
    have here : target base m (idx base E t) = base.dst i := by
      rw [eq,target,if_neg zero]
    have same := recv t ht here
    change part base m (idx base E t).1 x (idx base E t).2 =
      part base m (idx base E t).1 y (idx base E t).2 at same
    rw [eq,part,part] at same
    simpa only [dif_pos hi] using same

theorem plan {φ : ℕ → V} {a b : E → V} {c : E → ℝ} {N : ℕ}
    (paths : ℕ → Finset E → List (E × Bool))
    (ok : ∀ i ∈ base.ids, ∀ P, Walk a b (φ (base.src i))
      (φ (if m i P = 0 then base.src i else base.dst i)) (paths i P))
    (load : ∀ e, ∑ i : base.ids.toFinset, ∑ P, charge (m i P : ℝ) e (paths i P) ≤ (N:ℝ) * c e) :
    Plan φ (net base m) a b c N (fun t => Fin (width base m t))
      (fun t => paths (idx base E t).1 (idx base E t).2) where
  follows t ht := ok _ (index_session base t ht) _
  shared := by
    intro e
    simp only [sendCost,Fintype.card_fin,width,log_bits]
    rw [sum_times base m (fun j => charge (m j.1 j.2 : ℝ) e (paths j.1 j.2))]
    exact load e

#print axioms protocol
#print axioms plan
end PaperTools.Flow.Physical.Split
