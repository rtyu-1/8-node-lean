import Entropy.MaskLaw

/-!
# Subtracting private transmission budgets from a polymatroid

For a finite family of observed symbols, take the minimum over subsets
of the joint conditional entropy less the reserved cost of that subset.
The proof keeps masks as lists and never normalizes away trailing zeroes.
The result is a polymatroid. No assertion of entropicity is needed here.
-/
noncomputable section

namespace PaperTools.Tightening

open NCC41.ZeroRecovery

local instance : Std.Commutative join := ⟨join_comm⟩
local instance : Std.Associative join := ⟨join_assoc⟩
local instance : Std.IdempotentOp join := ⟨join_self⟩

def bundle (Y : ℕ → Mask) (S : Finset ℕ) : Mask :=
  S.fold join [] Y

@[simp] theorem bundle_empty (Y : ℕ → Mask) : bundle Y ∅ = [] :=
  Finset.fold_empty

theorem bundle_insert (Y : ℕ → Mask) {t : ℕ} {S : Finset ℕ} :
    bundle Y (insert t S) = join (Y t) (bundle Y S) :=
  Finset.fold_insert_idem

theorem bundle_union (Y : ℕ → Mask) (S T : Finset ℕ) :
    bundle Y (S ∪ T) = join (bundle Y S) (bundle Y T) := by
  induction S using Finset.induction_on with
  | empty => rw [Finset.empty_union, bundle_empty, zero_join]
  | @insert t S _ ih =>
    rw [Finset.insert_union, bundle_insert, bundle_insert, ih, join_assoc]

theorem bundle_subset (Y : ℕ → Mask) {S T : Finset ℕ} (st : S ⊆ T) :
    join (bundle Y S) (bundle Y T) = bundle Y T := by
  rw [← bundle_union, Finset.union_eq_right.mpr st]

theorem bundle_member (Y : ℕ → Mask) {t : ℕ} {S : Finset ℕ} (ht : t ∈ S) :
    join (Y t) (bundle Y S) = bundle Y S := by
  rw [← bundle_insert, Finset.insert_eq_of_mem ht]

/-- The minimized quantity for a particular choice of transmissions S. -/
def cost (H : Mask → ℝ) (K : Mask) (Y : ℕ → Mask) (r : ℕ → ℝ)
    (m : Mask) (S : Finset ℕ) : ℝ :=
  H (join (join K m) (bundle Y S)) - H K - ∑ t ∈ S, r t

def g (H : Mask → ℝ) (K : Mask) (E : Finset ℕ) (Y : ℕ → Mask) (r : ℕ → ℝ)
    (m : Mask) : ℝ :=
  E.powerset.inf' (Finset.powerset_nonempty E) (cost H K Y r m)

variable {H : Mask → ℝ} {K : Mask} {E : Finset ℕ} {Y : ℕ → Mask} {r : ℕ → ℝ}

theorem attain (H : Mask → ℝ) (K : Mask) (E : Finset ℕ) (Y : ℕ → Mask) (r : ℕ → ℝ)
    (m : Mask) : ∃ S ⊆ E, g H K E Y r m = cost H K Y r m S := by
  obtain ⟨S,hS,eq⟩ :=
    Finset.exists_mem_eq_inf' (Finset.powerset_nonempty E) (cost H K Y r m)
  exact ⟨S,Finset.mem_powerset.mp hS,eq⟩

theorem le_cost (m : Mask) {S : Finset ℕ} (hs : S ⊆ E) :
    g H K E Y r m ≤ cost H K Y r m S :=
  Finset.inf'_le _ (Finset.mem_powerset.mpr hs)

theorem preserve {A : Mask}
    (feas : ∀ S ⊆ E, ∑ t ∈ S, r t ≤ NCC41.ZeroRecovery.cond H (bundle Y S) (join K A)) :
    g H K E Y r A = NCC41.ZeroRecovery.cond H A K := by
  apply le_antisymm
  · have h := le_cost (H := H) (K := K) (Y := Y) (r := r) A (Finset.empty_subset E)
    simpa only [cost, bundle_empty, join_zero, Finset.sum_empty, sub_zero,
      NCC41.ZeroRecovery.cond] using h
  · obtain ⟨S,hS,hg⟩ := attain H K E Y r A
    rw [hg]
    have hh := feas S hS
    unfold NCC41.ZeroRecovery.cond at *
    unfold cost
    linarith only [hh]

theorem mono (h : Laws H) (Z X : Mask) :
    g H K E Y r Z ≤ g H K E Y r (join Z X) := by
  obtain ⟨S,hS,hg⟩ := attain H K E Y r (join Z X)
  rw [hg]
  apply le_trans (le_cost _ hS)
  unfold cost
  rw [← join_assoc K Z X, join_swap (join K Z) X (bundle Y S)]
  linarith only [h.mono (join (join K Z) (bundle Y S)) X]

/-- Conditional submodularity with a common lower observation. -/
private theorem common (h : Laws H) {c l u : Mask} (cl : join c l = l) (cu : join c u = u) :
    H (join l u) + H c ≤ H l + H u := by
  have d := h.diminish u c l
  unfold NCC41.ZeroRecovery.cond at d
  rw [cl, cu] at d
  linarith only [d]

private theorem contained {s t : Mask} (st : join s t = t) (p x : Mask) :
    join (join p s) (join (join p x) t) = join (join p x) t := by
  calc
    _ = join (join (join p p) x) (join s t) := by ac_rfl
    _ = _ := by rw [st, join_self]

private theorem joined (p x w s t : Mask) :
    join (join (join p x) s) (join (join p w) t) =
       join (join (join p w) x) (join s t) := by
  calc
    _ = join (join (join (join p p) w) x) (join s t) := by ac_rfl
    _ = _ := by rw [join_self]

theorem diminish (h : Laws H) (X Z W : Mask) :
    NCC41.ZeroRecovery.cond (g H K E Y r) X (join Z W) ≤
      NCC41.ZeroRecovery.cond (g H K E Y r) X Z := by
  obtain ⟨S,hs,es⟩ := attain H K E Y r (join Z X)
  obtain ⟨T,ht,et⟩ := attain H K E Y r (join Z W)
  have hi := le_cost (H := H) (K := K) (Y := Y) (r := r)
    Z (Finset.Subset.trans (Finset.inter_subset_left (s₂ := T)) hs)
  have hu := le_cost (H := H) (K := K) (Y := Y) (r := r)
    (join (join Z W) X) (Finset.union_subset hs ht)
  have d := common h
    (contained (bundle_subset Y (Finset.inter_subset_left (s₁ := S) (s₂ := T))) (join K Z) X)
    (contained (bundle_subset Y (Finset.inter_subset_right (s₁ := S) (s₂ := T))) (join K Z) W)
  rw [joined] at d
  have eq := Finset.sum_union_inter (s₁ := S) (s₂ := T) (f := r)
  unfold cost at hi hu es et
  rw [← join_assoc K Z X] at es
  rw [← join_assoc K Z W] at et
  rw [← join_assoc K (join Z W) X, ← join_assoc K Z W, bundle_union] at hu
  unfold NCC41.ZeroRecovery.cond
  linarith only [hi, hu, es, et, d, eq]

theorem laws (h : Laws H)
    (feas : ∀ S ⊆ E, ∑ t ∈ S, r t ≤ NCC41.ZeroRecovery.cond H (bundle Y S) K) :
    Laws (g H K E Y r) where
  zero := by
    have eq := preserve (H := H) (K := K) (E := E) (Y := Y) (r := r) (A := [])
      (by rw [join_zero]; exact feas)
    rw [eq, NCC41.ZeroRecovery.cond, join_zero, sub_self]
  mono := mono h
  diminish := diminish h

/-- All conditional increments decrease. In particular every recovery
identity of the original distribution remains valid after tightening. -/
theorem conditional (h : Laws H) (x z : Mask) :
    NCC41.ZeroRecovery.cond (g H K E Y r) x z ≤ NCC41.ZeroRecovery.cond H x (join K z) := by
  obtain ⟨S,hs,eq⟩ := attain H K E Y r z
  have est := le_cost (H := H) (K := K) (Y := Y) (r := r) (join z x) hs
  have d := h.diminish x (join K z) (bundle Y S)
  unfold cost at est eq
  rw [← join_assoc K z x, join_swap (join K z) x (bundle Y S)] at est
  unfold NCC41.ZeroRecovery.cond at d ⊢
  linarith only [est,eq,d]

theorem recovery (h : Laws H) {x z : Mask} (hx : H (join z x) = H z) :
    g H K E Y r (join z x) = g H K E Y r z := by
  have d := conditional (K := K) (E := E) (Y := Y) (r := r) h x z
  unfold NCC41.ZeroRecovery.cond at d
  rw [join_comm K z, NCC41.ZeroRecovery.extend h hx K, sub_self] at d
  exact le_antisymm (sub_nonpos.mp d) (mono h z x)

/-- Adding a symbol selected by the minimizing subset costs zero.
Otherwise insert that symbol in the subset to realize its discount. -/
theorem increment (h : Laws H) {t : ℕ} (ht : t ∈ E) (Z : Mask) :
    NCC41.ZeroRecovery.cond (g H K E Y r) (Y t) Z ≤
      max 0 (NCC41.ZeroRecovery.cond H (Y t) (join K Z) - r t) := by
  obtain ⟨S,hs,eq⟩ := attain H K E Y r Z
  by_cases mem : t ∈ S
  · apply le_trans _ (le_max_left _ _)
    have est := le_cost (H := H) (K := K) (Y := Y) (r := r) (join Z (Y t)) hs
    unfold cost at est eq
    rw [← join_assoc K Z (Y t), join_assoc (join K Z), bundle_member Y mem] at est
    exact sub_nonpos.mpr (est.trans_eq eq.symm)
  · apply le_trans _ (le_max_right _ _)
    have est := le_cost (H := H) (K := K) (Y := Y) (r := r) (join Z (Y t))
      (Finset.insert_subset ht hs)
    have d := h.diminish (Y t) (join K Z) (bundle Y S)
    unfold cost at est eq
    rw [← join_assoc K Z (Y t), bundle_insert, ← join_assoc _ (Y t) (bundle Y S),
      join_assoc (join K Z) (Y t) (Y t), join_self, join_swap (join K Z) (Y t) (bundle Y S),
      Finset.sum_insert mem] at est
    unfold NCC41.ZeroRecovery.cond at d ⊢
    linarith only [est,eq,d]

end PaperTools.Tightening

end
