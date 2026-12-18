import Simulation.Tightening
import Simulation.Token

/-!
# Principal extensions of a finite polymatroid

For each old element Y t adjoin a new element of rank at most c t in
its closure. The rank of an old observation x and a family S of new
elements is the minimum of H(x ∨ Y[T]) + c(S ∖ T) over subsets T of S.
All minima in the argument are finite and attained.
-/

noncomputable section
namespace PaperTools.Principal
open NCC41.ZeroRecovery Tightening

def value (H : Mask → ℝ) (Y : Nat → Mask) (c : Nat → ℝ) (x : Mask)
    (S T : Finset Nat) : ℝ :=
  H (join x (bundle Y T)) + (∑ t ∈ S, c t) - ∑ t ∈ T, c t

def rank (H : Mask → ℝ) (Y : Nat → Mask) (c : Nat → ℝ) (x : Mask)
    (S : Finset Nat) : ℝ :=
  S.powerset.inf' (Finset.powerset_nonempty S) (value H Y c x S)

variable {H : Mask → ℝ} {Y : Nat → Mask} {c : Nat → ℝ}

theorem witness (H : Mask → ℝ) (Y : Nat → Mask) (c : Nat → ℝ)
    (x : Mask) (S : Finset Nat) :
    ∃ T ⊆ S, rank H Y c x S = value H Y c x S T := by
  obtain ⟨T,hT,e⟩ := Finset.exists_mem_eq_inf' (Finset.powerset_nonempty S) (value H Y c x S)
  exact ⟨T,Finset.mem_powerset.mp hT,e⟩

theorem rank_le (x : Mask) {S T : Finset Nat} (sub : T ⊆ S) :
    rank H Y c x S ≤ value H Y c x S T :=
  Finset.inf'_le _ (Finset.mem_powerset.mpr sub)

theorem no_new (H : Mask → ℝ) (Y : Nat → Mask) (c : Nat → ℝ) (x : Mask) :
    rank H Y c x ∅ = H x := by
  obtain ⟨T,hT,e⟩ := witness H Y c x ∅
  have z := Finset.subset_empty.mp hT
  rw [e,z,value,bundle_empty,join_zero,Finset.sum_empty,add_zero,sub_zero]

theorem single (H : Mask → ℝ) (Y : Nat → Mask) (c : Nat → ℝ) (x : Mask) (t : Nat) :
    rank H Y c x {t} = min (H x + c t) (H (join x (Y t))) := by
  have b : bundle Y {t} = Y t := by
    change bundle Y (insert t ∅) = _
    rw [bundle_insert,bundle_empty,join_zero]
  apply le_antisymm
  · apply le_min
    · simpa [value,join_zero] using
        (rank_le (H := H) (Y := Y) (c := c) x (Finset.empty_subset ({t} : Finset ℕ)))
    · simpa [value,b] using
        (rank_le (H := H) (Y := Y) (c := c) x (Finset.Subset.refl ({t} : Finset ℕ)))
  · obtain ⟨T,hT,e⟩ := witness H Y c x {t}
    by_cases mem : t ∈ T
    · have eq := Finset.Subset.antisymm hT (Finset.singleton_subset_iff.mpr mem)
      rw [e,eq,value,b,add_sub_cancel_right]
      exact min_le_right _ _
    · have empty : T = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro j hj
        exact mem ((Finset.mem_singleton.mp (hT hj)) ▸ hj)
      rw [e,empty,value,bundle_empty,join_zero,Finset.sum_empty,sub_zero,Finset.sum_singleton]
      exact min_le_left _ _

theorem rank_mono (h : Laws H) (hc : ∀ i, 0 ≤ c i) {x y : Mask} (old : join x y = y)
    {S U : Finset Nat} (st : S ⊆ U) :
    rank H Y c x S ≤ rank H Y c y U := by
  obtain ⟨T,hT,e⟩ := witness H Y c y U
  rw [e]
  have inter : S ∩ T ⊆ S := Finset.inter_subset_left
  apply le_trans (rank_le _ inter)
  have b : join (join x (bundle Y (S ∩ T))) (join y (bundle Y T)) =
      join y (bundle Y T) := by
    rw [NCC41.Paper.Constructive.maskSwap,old,bundle_subset Y Finset.inter_subset_right]
  have m := h.mono (join x (bundle Y (S ∩ T))) (join y (bundle Y T))
  rw [b] at m
  have total := Finset.sum_union_inter (s₁ := S) (s₂ := T) (f := c)
  have le : ∑ i ∈ S ∪ T, c i ≤ ∑ i ∈ U, c i :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.union_subset st hT) (fun i _ _ => hc i)
  unfold value
  linarith only [m,total,le]

private theorem common (h : Laws H) {x y z : Mask}
    (xz : join z x = x) (yz : join z y = y) :
    H z + H (join x y) ≤ H x + H y := by
  have r := h.diminish y z x
  unfold NCC41.ZeroRecovery.cond at r
  rw [xz,yz] at r
  linarith only [r]

theorem rank_submod (h : Laws H) (Y : Nat → Mask) (c : Nat → ℝ)
    {x y z : Mask} (xz : join z x = x) (yz : join z y = y) (S U : Finset Nat) :
    rank H Y c z (S ∩ U) + rank H Y c (join x y) (S ∪ U) ≤
      rank H Y c x S + rank H Y c y U := by
  obtain ⟨T,hT,eT⟩ := witness H Y c x S
  obtain ⟨V,hV,eV⟩ := witness H Y c y U
  rw [eT,eV]
  have sub : T ∩ V ⊆ S ∩ U := fun _ htv =>
    Finset.mem_inter.mpr ⟨hT (Finset.mem_inter.mp htv).1, hV (Finset.mem_inter.mp htv).2⟩
  apply le_trans (add_le_add (rank_le _ sub) (rank_le _ (Finset.union_subset_union hT hV)))
  have smallx : join (join z (bundle Y (T ∩ V))) (join x (bundle Y T)) = join x (bundle Y T) := by
    rw [NCC41.Paper.Constructive.maskSwap,xz,bundle_subset Y Finset.inter_subset_left]
  have smally : join (join z (bundle Y (T ∩ V))) (join y (bundle Y V)) = join y (bundle Y V) := by
    rw [NCC41.Paper.Constructive.maskSwap,yz,bundle_subset Y Finset.inter_subset_right]
  have hh := common h smallx smally
  rw [NCC41.Paper.Constructive.maskSwap] at hh
  unfold value
  rw [bundle_union]
  linarith only [hh, Finset.sum_union_inter (s₁ := S) (s₂ := U) (f := c),
    Finset.sum_union_inter (s₁ := T) (s₂ := V) (f := c)]

def extendH (H : Mask → ℝ) (Y : Nat → Mask) (c : Nat → ℝ) (N : Nat)
    (m : Mask) : ℝ :=
  rank H Y c (m.drop N) (marks N m)

private theorem self_sub (z w : Mask) : join z (join z w) = join z w := by
  rw [← join_assoc,join_self]

theorem laws (h : Laws H) (hc : ∀ t, 0 ≤ c t) (Y : Nat → Mask) (N : Nat) :
    Laws (extendH H Y c N) where
  zero := by rw [extendH,List.drop_nil,marks_nil,no_new,h.zero]
  mono z x := by
    simp only [extendH,drop_join,marks_join]
    exact rank_mono h hc (self_sub _ _) Finset.subset_union_left
  diminish x z w := by
    have d := rank_submod h Y c (self_sub (z.drop N) (w.drop N))
      (self_sub (z.drop N) (x.drop N)) (marks N z ∪ marks N w) (marks N z ∪ marks N x)
    have sub : marks N z ⊆ (marks N z ∪ marks N w) ∩ (marks N z ∪ marks N x) :=
      Finset.subset_inter Finset.subset_union_left Finset.subset_union_left
    have m := rank_mono (Y := Y) h hc (join_self (z.drop N)) sub
    have union : (marks N z ∪ marks N w) ∪ (marks N z ∪ marks N x) =
        marks N z ∪ marks N w ∪ marks N x := by
      rw [← Finset.union_assoc, Finset.union_eq_left.mpr Finset.subset_union_left]
    have old : join (join (z.drop N) (w.drop N)) (join (z.drop N) (x.drop N)) =
        join (join (z.drop N) (w.drop N)) (x.drop N) := by
      rw [← join_assoc,join_comm (join _ _) (z.drop N), self_sub]
    rw [union,old] at d
    simp only [NCC41.ZeroRecovery.cond,extendH,drop_join,marks_join]
    linarith only [m,d]

theorem pad_H (H : Mask → ℝ) (Y : Nat → Mask) (c : Nat → ℝ) (N : Nat) (m : Mask) :
    extendH H Y c N (pad N m) = H m := by
  rw [extendH,drop_pad,marks_pad,no_new]

variable {N t : Nat}

theorem cheap (h : Laws H) (Y : Nat → Mask) (c : Nat → ℝ) (ht : t < N) :
    extendH H Y c N (token t) ≤ c t := by
  rw [extendH,drop_token ht,marks_token ht,single,h.zero,zero_add]
  exact min_le_left _ _

theorem encode (h : Laws H) (hc : ∀ t, 0 ≤ c t) (Y : Nat → Mask) (ht : t < N) :
    extendH H Y c N (join (pad N (Y t)) (token t)) = extendH H Y c N (pad N (Y t)) := by
  apply le_antisymm _ ((laws h hc Y N).mono _ _)
  rw [pad_H,extendH,drop_join,marks_join,drop_token ht,marks_token ht,
    drop_pad,marks_pad,Finset.empty_union,join_zero,single,join_self]
  exact min_le_right _ _

theorem decode (h : Laws H) (hc : ∀ t, 0 ≤ c t) (ht : t < N) {z : Mask}
    (defn : c t = NCC41.ZeroRecovery.cond H (Y t) z) :
    extendH H Y c N (join (join (pad N z) (token t)) (pad N (Y t))) =
      extendH H Y c N (join (pad N z) (token t)) := by
  have encoded := NCC41.ZeroRecovery.extend (laws h hc Y N) (encode h hc Y ht) (pad N z)
  rw [join_comm (pad N (Y t)) (pad N z)] at encoded
  rw [join_swap,encoded,← pad_join,pad_H,extendH,drop_join,marks_join,drop_token ht,
    marks_token ht,drop_pad,marks_pad,Finset.empty_union,join_zero,single,
    defn,NCC41.ZeroRecovery.cond,add_sub_cancel,min_self]

#print axioms laws
#print axioms cheap
#print axioms encode
#print axioms decode
end PaperTools.Principal
