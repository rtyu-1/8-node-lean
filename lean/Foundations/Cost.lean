import Foundations.PaperBound
import Foundations.Algebra
import Foundations.Recovery

-- Omit unused constructor equality lemmas that require propositional extensionality.
set_option genInjectivity false

/-! A constructive form of the directional accounting argument.
There are no choices of representatives, only finite lists. The graph,
conditional-entropy and simulation interfaces are explicit. -/
namespace NCC41.Paper.Constructive
open Std Lean.Grind NoAxioms Bound
open AddCommMonoid ZeroRecovery

variable {M : Type} [CommRing M]

theorem bill0 (I : List Nat) (r : Nat → M) :
    bill I (fun _ => 0) r = 0 := by
  induction I with
  | nil => rfl
  | cons i l ih =>
    change 0 * r i + bill l (fun _ => 0) r = 0
    rw [Semiring.zero_mul, zero_add, ih]

theorem billSum (I : List Nat) (a b r : Nat → M) :
    bill I (fun i => a i + b i) r = bill I a r + bill I b r := by
  induction I with
  | nil => exact (zero_add 0).symm
  | cons i l ih =>
    change (a i + b i) * r i + bill l _ r =
      (a i * r i + bill l a r) + (b i * r i + bill l b r)
    rw [Semiring.right_distrib, ih, swap]

theorem billScale (I : List Nat) (w : M) (a r : Nat → M) :
    bill I (fun i => w * a i) r = w * bill I a r := by
  induction I with
  | nil => exact (Semiring.mul_zero w).symm
  | cons i l ih =>
    change (w * a i) * r i + bill l _ r = w * (a i * r i + bill l a r)
    rw [Semiring.left_distrib, ih, Semiring.mul_assoc]

theorem subPlus (x y : M) : (x-y)+y=x := by
  rw [AddCommGroup.sub_eq_add_neg, add_assoc, AddCommGroup.neg_add_cancel, add_zero]

theorem billChange (I : List Nat) (K L : Bits) (r : Nat → M) :
    bill I (changeBy K L) r + bill I (flag K) r = bill I (flag L) r := by
  induction I with
  | nil => exact zero_add _
  | cons i l ih =>
    change ((flag L i - flag K i) * r i + bill l (changeBy K L) r) +
        (flag K i * r i + bill l (flag K) r) = flag L i * r i + bill l (flag L) r
    rw [swap, ih, ← Semiring.right_distrib, subPlus]

theorem selectedBill (ids : List Nat) (a : Child M) (K L : Bits) (r : Nat → M) :
    bill ids (fun i => a.coeff i * changeBy K L i) r =
      bill ids a.coeff (selected K L r) := by
  induction ids with
  | nil => rfl
  | cons i is ih =>
    change (a.coeff i * changeBy K L i) * r i + bill is _ r =
      a.coeff i * (changeBy K L i * r i) + bill is a.coeff (selected K L r)
    rw [Semiring.mul_assoc, ih]

/-- Observations are given in the component form. A symbol is paired
with the list of all local observations of the sender's component before
that symbol, including the information revealed by conditioning. -/
structure Data (M : Type) where
  ids : List Nat
  src : Nat → Nat
  dst : Nat → Nat
  sender : Nat → Nat
  receiver : Nat → Nat
  comp : Nat → List Nat → Nat → Prop
  unknown : Nat → List Nat → Bits → Nat → Prop
  symbol : Nat → List Nat
  obs : Nat → Nat → List Nat → Bits → Mask
  tape : List Nat → Mask
  value : Nat → Mask
  payload : Nat → Mask
  H : Mask → M
  r : Nat → M

namespace Data
variable (p : Data M)
def chargeAt (t : Nat) (v : Mask) := ZeroRecovery.cond p.H (p.payload t) v

def given (K : Bits) : List Nat → Mask
  | [] => []
  | i :: is => join (if K i then p.value i else []) (given K is)

def jointH (F : List Nat) (K : Bits) := p.H (join (p.tape F) (p.given K p.ids))

def q : Table M := fun d F K =>
  ((p.symbol d).map fun t => p.chargeAt t (p.obs d t F K)).sum

def Separated (F : List Nat) (i : Nat) : Prop :=
  ∃ d, ¬(p.comp d F (p.src i) ↔ p.comp d F (p.dst i))

variable [LE M] [LT M] [IsLinearOrder M] [LawfulOrderLT M] [OrderedRing M]

/-- The entropy model supplies the component-form observation masks,
the chain-rule decomposition and the projected schedule across each
separating cut, including the two decoders. -/
structure Entropy : Prop where
  laws : Laws p.H
  unknown_iff : ∀ d F K i, p.unknown d F K i ↔ p.comp d F (p.src i) ∧ K i ≠ true
  refineObs : ∀ d F G K L, (∀ v, p.comp d F v → p.comp d G v) →
    (∀ i, p.unknown d F K i → p.unknown d G L i) →
    ∀ t, ∃ more, join (p.obs d t G L) more = p.obs d t F K
  deterministic : ∀ d F K, (∀ i, ¬p.unknown d F K i) →
    ∀ t ∈ p.symbol d, p.H (join (p.obs d t F K) (p.payload t)) = p.H (p.obs d t F K)
  independent : ∀ K, p.H (p.given K p.ids) = bill p.ids (flag K) p.r
  chain : ∀ F : List Nat, F.Nodup → ∀ K, joint F K p.q + p.H (p.given K p.ids) = p.jointH F K
  cut : ∀ F i, i ∈ p.ids → p.Separated F i →
    ∃ a b es, CutRun p.H a b [] (p.tape F) es ∧ Split p.H [] a b ∧
      p.H (join (join (p.tape F) a) (p.value i)) = p.H (join (p.tape F) a) ∧
      p.H (join (join (p.tape F) b) (p.value i)) = p.H (join (p.tape F) b)

omit [CommRing M] [LE M] [LT M] [IsLinearOrder M] [LawfulOrderLT M] [OrderedRing M] in
theorem known (K : Bits) {i : Nat} (xs : List Nat) (hi : i ∈ xs) (k : K i = true) :
    join (p.given K xs) (p.value i) = p.given K xs := by
  induction hi with
  | head tail =>
    rw [given, if_pos k, join_swap, join_self]
  | tail j _ ih =>
    rw [given,join_assoc,ih]

omit [LawfulOrderLT M] in
theorem recover (h : p.Entropy) {F : List Nat} {K L : Bits}
    (changed : ∀ i ∈ p.ids, K i ≠ L i → p.Separated F i) :
    p.H (join (join (p.tape F) (p.given K p.ids)) (p.given L p.ids)) = p.jointH F K := by
  let z := join (p.tape F) (p.given K p.ids)
  suffices aux : ∀ xs : List Nat, (∀ i ∈ xs, i ∈ p.ids) →
      p.H (join z (p.given L xs)) = p.H z from aux p.ids (fun _ hx => hx)
  intro xs
  induction xs with
  | nil => intro _; rw [given,join_zero]
  | cons i is ih =>
    intro sub
    have hi := sub i List.mem_cons_self
    rw [given]
    apply joinRecovery h.laws _ (ih (fun j hj => sub j (List.mem_cons_of_mem _ hj)))
    cases hl : L i with
    | false => exact congrArg p.H (join_zero z)
    | true =>
      change p.H (join z (p.value i)) = p.H z
      cases hk : K i with
      | true =>
        unfold z
        rw [join_assoc, p.known K p.ids hi hk]
      | false =>
        have diff : K i ≠ L i := fun e => Bool.noConfusion (hk.symm.trans (e.trans hl))
        obtain ⟨a,b,es,run,indep,left,right⟩ := h.cut F i hi (changed i hi diff)
        exact extend h.laws (crypto h.laws run indep left right) (p.given K p.ids)

omit [LawfulOrderLT M] in
theorem recovery (h : p.Entropy) (F : List Nat) (K L : Bits)
    (changed : ∀ i ∈ p.ids, K i ≠ L i → p.Separated F i) : p.jointH F K = p.jointH F L := by
  have x := p.recover h changed
  rw [join_swap] at x
  exact x.symm.trans (p.recover h (K := L) (L := K) (fun i hi ne => changed i hi (fun e => ne e.symm)))

omit [LawfulOrderLT M] in
theorem pairing (h : p.Entropy) {d F G K L}
    (hc : ∀ v, p.comp d F v → p.comp d G v)
    (hk : ∀ i, p.comp d F (p.src i) → L i = true → K i = true) :
    p.q d F K ≤ p.q d G L := by
  have sub : ∀ i, p.unknown d F K i → p.unknown d G L i := by
    intro i hi
    have x := (h.unknown_iff d F K i).mp hi
    exact (h.unknown_iff d G L i).mpr ⟨hc _ x.1,fun hl => x.2 (hk i x.1 hl)⟩
  unfold q
  apply sumRows
  intro t
  obtain ⟨more,eq⟩ := h.refineObs d F G K L hc sub t
  rw [← eq]
  exact h.laws.diminish _ _ _

omit [LT M] [IsLinearOrder M] [LawfulOrderLT M] [OrderedRing M] in
theorem free (h : p.Entropy) {d F K} (hk : ∀ i, p.comp d F (p.src i) → K i = true) :
    p.q d F K = 0 := by
  have empty : ∀ i, ¬p.unknown d F K i :=
    fun i hi => let x := (h.unknown_iff d F K i).mp hi; x.2 (hk i x.1)
  have eq := h.deterministic d F K empty
  unfold q
  generalize p.symbol d = es at eq ⊢
  induction es with
  | nil => rfl
  | cons t l ih =>
    have hz : p.chargeAt t (p.obs d t F K) = 0 := by
      unfold chargeAt ZeroRecovery.cond
      rw [eq t List.mem_cons_self,AddCommGroup.sub_eq_add_neg,AddCommGroup.add_neg_cancel]
    rw [List.map_cons,List.sum_cons,hz,zero_add]
    exact ih (fun x hx => eq x (List.mem_cons_of_mem t hx))

omit [LawfulOrderLT M] in
theorem qNonneg (h : p.Entropy) (d F K) : 0 ≤ p.q d F K := by
  unfold q
  induction p.symbol d with
  | nil => exact IsPreorder.le_refl _
  | cons t l ih =>
    have nn : 0 ≤ p.chargeAt t (p.obs d t F K) := by
      unfold chargeAt ZeroRecovery.cond
      apply (OrderedAdd.add_le_left_iff (p.H (p.obs d t F K))).mpr
      rw [zero_add,subPlus]
      exact h.laws.mono _ _
    exact Eq.subst (motive := fun z => z ≤ _) (zero_add 0) (sumLE nn ih)

omit [LawfulOrderLT M] in
theorem separation (h : p.Entropy) (F : List Nat) (K L : Bits) (valid : F.Nodup)
    (changed : ∀ i ∈ p.ids, K i ≠ L i → p.Separated F i) :
    bill p.ids (changeBy K L) p.r + joint F L p.q = joint F K p.q := by
  have same : (bill p.ids (changeBy K L) p.r + joint F L p.q) +
      bill p.ids (flag K) p.r = joint F K p.q + bill p.ids (flag K) p.r := by
    rw [add_comm _ (joint F L p.q), add_assoc, billChange,
      ← h.independent L, ← h.independent K, h.chain F valid, h.chain F valid, p.recovery h F K L changed]
  exact le_antisymm ((OrderedAdd.add_le_left_iff (bill p.ids (flag K) p.r)).mpr (by rw [same]; exact IsPreorder.le_refl _))
    ((OrderedAdd.add_le_left_iff (bill p.ids (flag K) p.r)).mpr (by rw [same]; exact IsPreorder.le_refl _))

end Data

variable [LE M] [LT M] [IsLinearOrder M] [LawfulOrderLT M] [OrderedRing M]
variable [DecidableLE M]
def edgeTotal (p : Data M) (edges : List (Link M)) :=
  (edges.map fun e => e.price * p.H (p.tape e.dirs)).sum

omit [CommRing M] [LE M] [LT M] [IsLinearOrder M] [LawfulOrderLT M] [OrderedRing M] [DecidableLE M] in
theorem empty (p : Data M) (is : List Nat) : p.given off is = [] := by
  induction is with
  | nil => rfl
  | cons i is ih => exact ih

omit [LT M] [IsLinearOrder M] [LawfulOrderLT M] [OrderedRing M] [DecidableLE M] in
theorem initialEq (p : Data M) (h : p.Entropy) (edges : List (Link M)) :
    initial edges p.q = edgeTotal p edges := by
  induction edges with
  | nil => rfl
  | cons e es ih =>
    have one := h.chain e.dirs e.valid off
    unfold Data.jointH at one
    rw [empty, h.laws.zero, add_zero, join_zero] at one
    change e.price * joint e.dirs off p.q + initial es p.q =
      e.price * p.H (p.tape e.dirs) + edgeTotal p es
    rw [one, ih]

theorem maskSwap (a b c d : Mask) :
    join (join a b) (join c d) = join (join a c) (join b d) := by
  rw [← join_assoc, join_swap a b c, join_assoc]

end NCC41.Paper.Constructive
