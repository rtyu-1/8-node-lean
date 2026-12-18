import Contraction.Geometry

/-!
# Directional charges as conditional mutual information

Each local state keeps public messages, the selected private inputs of
that block, and its boundary prefix. The global state contains the public
and selected messages of all blocks and the entire cross-block prefix.
-/

noncomputable section

namespace PaperTools.Innovation
open Diagram NCC41.ZeroRecovery NCC41.Paper NCC41.Paper.Bound NCC41.Paper.Constructive

def localBits (p : Data ℝ) (a : Child ℝ) (K L : Bits) (b : Nat) : Bits :=
  fun i => if a.block (p.src i) = b then L i else K i

def context (g : Diagram) (t : Nat) (F : List Nat) (K : Bits) : Mask :=
  join (g.tape F (earlier t)) (Data.collect g.value K g.ids)

def localState (g : Diagram) (p : Data ℝ) (a : Child ℝ) (K L : Bits) (t b : Nat) : Mask :=
  context g t (a.boundary b) (localBits p a K L b)

def globalState (g : Diagram) (a : Child ℝ) (L : Bits) (t : Nat) : Mask :=
  context g t a.dirs L

variable {Ω : Type} [Fintype Ω] {g : Diagram} {μ : Law Ω} {v : Nat → Ω → Nat}
  {a : Child ℝ} {K L : Bits} {d t i : Nat}
local notation "p" => (g.data μ v)
structure Step (g : Diagram) (μ : Law Ω) (v : Nat → Ω → Nat) (a : Child ℝ)
    (K L : Bits) (d t : Nat) : Prop where
  recv : (g.data μ v).chargeAt t ((g.data μ v).obs d t (a.boundary (a.block ((g.data μ v).receiver d))) K) =
    NCC41.ZeroRecovery.cond (g.data μ v).H (g.payload t)
      (localState g (g.data μ v) a K L t (a.block ((g.data μ v).receiver d)))
  send : (g.data μ v).chargeAt t ((g.data μ v).obs d t (a.boundary (a.block ((g.data μ v).sender d))) L) =
    NCC41.ZeroRecovery.cond (g.data μ v).H (g.payload t)
      (localState g (g.data μ v) a K L t (a.block ((g.data μ v).sender d)))
  globalEq : (g.data μ v).chargeAt t ((g.data μ v).obs d t (a.boundary (a.block ((g.data μ v).sender d))) L) =
    NCC41.ZeroRecovery.cond (g.data μ v).H (g.payload t) (globalState g a L t)
  both : (g.data μ v).chargeAt t ((g.data μ v).obs d t (a.boundary (a.block ((g.data μ v).sender d))) L) =
    NCC41.ZeroRecovery.cond (g.data μ v).H (g.payload t)
      (join (localState g (g.data μ v) a K L t (a.block ((g.data μ v).receiver d)))
        (localState g (g.data μ v) a K L t (a.block ((g.data μ v).sender d))))
  nonneg : 0 ≤ (g.data μ v).chargeAt t ((g.data μ v).obs d t (a.boundary (a.block ((g.data μ v).receiver d))) K) -
    (g.data μ v).chargeAt t ((g.data μ v).obs d t (a.boundary (a.block ((g.data μ v).sender d))) L)

/-- Once the source and destination are in distinct blocks the receiver's
entire boundary transcript alone recovers the message. -/
theorem recover (run : Executes g μ v) (geo : Geometry g a) (hi : i ∈ (p).ids)
    (crossing : a.block ((p).src i) ≠ a.block ((p).dst i)) :
    (p).H (join ((p).tape (a.boundary (a.block ((p).dst i)))) ((p).value i)) =
      (p).H ((p).tape (a.boundary (a.block ((p).dst i)))) := by
  have sep : (p).Separated (a.boundary (a.block ((p).dst i))) i := by
    apply (g.separated_iff μ v _ _ (geo.source i hi)).mpr
    intro reach
    exact crossing (geo.at_source reach.symm)
  obtain ⟨_,_,_,cut,indep,left,right⟩ := run.entropy.cut _ i hi sep
  exact crypto run.entropy.laws cut indep left right

private theorem chargeFormula (run : Executes g μ v) (ht : t ∈ (p).symbol d)
    (F : List Nat) (K : Bits) :
    (p).chargeAt t ((p).obs d t F K) = NCC41.ZeroRecovery.cond (p).H (g.payload t) (context g t F K) := by
  have term := run.schedule.network.protocol.asPrefixes.component d t F K ht
  rw [Diagram.given_eq] at term
  unfold context
  rw [g.tape_eq μ v]
  exact term

/-- Edges outside the sender component and extra conditioning on outside
inputs do not affect a term. Both directions of the refinement follow
from the actual replayed protocol. -/
private theorem obs_eq (run : Executes g μ v) {F F' : List Nat}
    (hc : ∀ w, (p).comp d F w ↔ (p).comp d F' w)
    (hk : ∀ j, (p).comp d F ((p).src j) → K j = L j) :
    (p).obs d t F K = (p).obs d t F' L := by
  have hu : ∀ j, (p).unknown d F K j ↔ (p).unknown d F' L j := by
    intro j
    rw [run.entropy.unknown_iff,run.entropy.unknown_iff,← hc]
    exact ⟨fun h => ⟨h.1, (hk j h.1) ▸ h.2⟩,fun h => ⟨h.1, (hk j h.1).symm ▸ h.2⟩⟩
  obtain ⟨x,hx⟩ := run.entropy.refineObs d F F' K L
    (fun w => (hc w).mp) (fun j => (hu j).mp) t
  obtain ⟨y,hy⟩ := run.entropy.refineObs d F' F L K
    (fun w => (hc w).mpr) (fun j => (hu j).mpr) t
  have h₁ : join ((p).obs d t F K) ((p).obs d t F' L) = (p).obs d t F K := by
    rw [← hx,join_swap,join_self]
  have h₂ : join ((p).obs d t F' L) ((p).obs d t F K) = (p).obs d t F' L := by
    rw [← hy,join_swap,join_self]
  exact h₁.symm.trans ((join_comm _ _).trans h₂)


/-- Mask inclusion. It is useful even for observations in different
alphabets, since the two mask operations leave the ambient law fixed. -/
private def Part (small large : Mask) := join large small = large

private theorem Part.both {x y z : Mask} (hx : Part x z) (hy : Part y z) :
    Part (join x y) z := by
  unfold Part at *
  rw [← join_assoc,hx,hy]

private theorem Part.pair {x y z w : Mask} (hx : Part x z) (hy : Part y w) :
    Part (join x y) (join z w) := by
  unfold Part at *
  rw [maskSwap,hx,hy]

private theorem Part.left {x y : Mask} (h : Part x y) (z : Mask) :
    Part x (join y z) := by
  unfold Part at *
  rw [join_swap,h]

private theorem tape_part {F F' : List Nat} (h : F ⊆ F') (ts : List Nat) :
    Part (g.tape F ts) (g.tape F' ts) := by
  induction ts with
  | nil => rfl
  | cons j js ih =>
    rw [tape,tape]
    by_cases hj : g.dir j ∈ F
    · rw [if_pos hj,if_pos (h hj)]
      exact ih.pair (join_self _)
    · rw [if_neg hj]
      split
      · exact ih.left _
      · exact ih

private theorem inputs_part {J : List Nat}
    (sub : ∀ j ∈ J, K j = true → L j = true) :
    Part (Data.collect g.value K J) (Data.collect g.value L J) := by
  induction J with
  | nil => rfl
  | cons j js ih =>
    rw [Data.collect,Data.collect]
    apply Part.pair _ (ih (fun u hu => sub u (List.mem_cons_of_mem _ hu)))
    cases eq : K j with
    | true => rw [sub _ List.mem_cons_self eq]; exact join_self _
    | false => exact join_zero _

theorem local_join_global (geo : Geometry g a)
    (ordered : ∀ i ∈ (p).ids, K i = true → L i = true) (t s : Nat) :
    join (globalState g a L t) (localState g p a K L t s) = globalState g a L t := by
  apply Part.pair
  · apply tape_part
    intro e he
    exact ((geo.boundary s e).mp he).1
  · apply inputs_part
    intro j hj
    unfold localBits
    split
    · exact id
    · exact ordered j hj

private theorem sender_same (geo : Geometry g a) (d : Nat) :
    ∀ w, (p).comp d (a.boundary (a.block ((p).sender d))) w ↔ (p).comp d a.dirs w := by
  have rhs : ∀ w, g.comp d a.dirs w →
      g.comp d (a.boundary (a.block (node (g.sender d)))) w := by
    apply Geometry.comp_transfer
    · intro e he
      exact ((geo.directions _).mp ((geo.boundary _ _).mp he).1).1
    · intro e _ outside _ inside
      exact outside ((geo.boundary _ _).mp inside).1
  exact fun w => ⟨geo.out_of_block (fun _ h => h) w, rhs w⟩

theorem step (run : Executes g μ v) (geo : Geometry g a)
    (ordered : ∀ i ∈ (p).ids, K i = true → L i = true)
    (hd : d ∈ a.dirs) (ht : t ∈ (p).symbol d) : Step g μ v a K L d t := by
  let sender := a.block ((p).sender d)
  let receiver := a.block ((p).receiver d)
  let x := localState g p a K L t sender
  let z := localState g p a K L t receiver
  let global := globalState g a L t
  let c := NCC41.ZeroRecovery.cond (p).H (g.payload t)
  let r := (p).chargeAt t ((p).obs d t (a.boundary sender) L)
  let b := (p).chargeAt t ((p).obs d t (a.boundary receiver) K)
  have recv : b = c z := by
    apply Eq.trans _ (chargeFormula run ht (a.boundary receiver) (localBits p a K L receiver))
    apply congrArg ((p).chargeAt t)
    apply obs_eq run (fun _ => Iff.rfl)
    intro j hj
    have tgt : receiver = a.block (node (g.receiver d)) := by
      change a.block (node (g.target d)) = _
      rw [target,if_pos ((geo.directions d).mp hd).1]
    have neq : a.block ((p).src j) ≠ receiver := by
      rw [tgt] at hj ⊢
      exact geo.off_target hd ((g.comp_node _ _ _).mp hj)
    exact (if_neg neq).symm
  have send : r = c x := by
    apply Eq.trans _ (chargeFormula run ht (a.boundary sender) (localBits p a K L sender))
    apply congrArg ((p).chargeAt t)
    apply obs_eq run (fun _ => Iff.rfl)
    intro j hj
    have same : a.block ((p).src j) = sender :=
      geo.at_source ((g.comp_node _ _ _).mp hj)
    exact (if_pos same).symm
  have allEq : r = c global := by
    apply Eq.trans _ (chargeFormula run ht a.dirs L)
    apply congrArg ((p).chargeAt t)
    exact obs_eq run (sender_same (μ := μ) (v := v) geo d) (fun _ _ => rfl)
  have both : r = c (join z x) := by
    have subset : Part (join z x) global :=
      Part.both (local_join_global geo ordered t receiver) (local_join_global geo ordered t sender)
    apply le_antisymm
    · rw [allEq]
      have h := run.entropy.laws.diminish (g.payload t) (join z x) global
      rw [join_comm (join z x) global,show join global (join z x) = global from subset] at h
      exact h
    · rw [send,join_comm z x]
      exact run.entropy.laws.diminish (g.payload t) x z
  refine ⟨recv,send,allEq,both,sub_nonneg.mpr ?_⟩
  change r ≤ b
  rw [both,recv]
  exact run.entropy.laws.diminish (g.payload t) z x

#print axioms recover
#print axioms local_join_global
#print axioms step
end PaperTools.Innovation
