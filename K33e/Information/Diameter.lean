import K33e.Weights.Protection
import K33e.Information.Entropy

/-! From the geometric diameter test to the protocol potential.
The test list contains the source once, even if the source also passes the
threshold. Vertices, demands and channel symbols have unrelated types. -/
noncomputable section
namespace K33e.Entropy
open Protocol Lean.Grind Std Classical
open Protection (Rows mass lam value Tight Metric Joint)

variable {V R : Type} [CommRing R]

def others (nodes : List V) (s : V) (T : Region V) :=
  nodes.filter (fun z => decide (z ≠ s ∧ T z))

theorem mem_others {nodes : List V} {s z : V} {T : Region V} :
    z ∈ others nodes s T ↔ z ∈ nodes ∧ z ≠ s ∧ T z := by simp [others]

theorem tax_sum (nodes : List V) (tax : V → R) (s : V) (T : Region V) :
    Layers.total nodes (fun z => debit tax s z * bit R (T z)) =
      Protection.total tax (others nodes s T) := by
  induction nodes with
  | nil => rfl
  | cons x xs ih =>
    unfold others Layers.total at *
    rw [List.map_cons, List.sum_cons, ih, List.filter_cons]
    by_cases e : x = s <;> by_cases f : T x <;>
      simp [e, f, debit, bit, Protection.total] <;> grind only

theorem balance (nodes : List V) (all : ∀ x, x ∈ nodes)
    (k : R) (r : Rows R V) (s : V) (T : Region V) :
    budget nodes r (lam k r) s T = value k r (s :: others nodes s T) := by
  have event : (fun H : Region V => ∃ z ∈ s :: others nodes s T, H z) =
      (fun H => H s ∨ ∃ z, T z ∧ H z) := by
    funext H
    simp only [List.mem_cons,mem_others,all,true_and]
    apply propext
    constructor
    · rintro ⟨z,rfl | ⟨_,hz⟩,h⟩
      · exact .inl h
      · exact .inr ⟨z,hz,h⟩
    · rintro (hs | ⟨z,hz,h⟩)
      · exact ⟨s,.inl rfl,hs⟩
      · by_cases e : z = s
        · exact ⟨z,.inl e,h⟩
        · exact ⟨z,.inr ⟨e,hz⟩,h⟩
  have inc : Layers.total r (fun a => weight s a * bit R (hit a T)) =
      mass r (fun H => (∃ z, T z ∧ H z) ∧ ¬ H s) := by
    unfold Layers.total mass
    clear event
    induction r with
    | nil => rfl
    | cons a r ih =>
      rw [List.map_cons, List.sum_cons, Protection.total, ih]
      by_cases h : a.2 s <;> by_cases t : ∃ z, T z ∧ a.2 z <;>
        simp only [weight, region, hit, bit, h, t, not_true_eq_false, not_false_eq_true,
          and_true, and_false, if_true, if_false] <;> grind only
  unfold budget value
  rw [tax_sum,inc,event,Protection.mass_union r (fun H => H s)
    (fun H => ∃ z, T z ∧ H z), Protection.total]
  unfold lam
  grind only

theorem singleton (nodes : List V) (nd : nodes.Nodup) (all : ∀ x, x ∈ nodes)
    (k : R) (r : Rows R V) (u v : V) :
    budget nodes r (lam k r) u (fun z => z = v) =
      (if u = v then 0 else k - mass r (fun H => H u ∧ H v)) := by
  rw [balance nodes all, ← Protection.score_old (fun _ _ => (0:R))]
  split
  · next h =>
      subst v
      have nil : others nodes u (fun z => z = u) = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        simp [mem_others]
      rw [nil]
      exact Protection.score_one _ _ _ _
  · next h =>
      have singles : ∀ z, z ∈ others nodes u (fun z => z = v) ↔ z = v := by
        intro z
        rw [mem_others]
        exact ⟨fun a => a.2.2,fun e => ⟨all _,e ▸ Ne.symm h,e⟩⟩
      have one : others nodes u (fun z => z = v) = [v] := by
        have nodup : (others nodes u (fun z => z = v)).Nodup := nd.filter _
        generalize others nodes u (fun z => z = v) = l at singles nodup ⊢
        cases l with
        | nil => have := (singles v).mpr rfl; contradiction
        | cons x xs =>
          have eq := (singles x).mp List.mem_cons_self
          subst x
          have nil : xs = [] := by
            apply List.eq_nil_iff_forall_not_mem.mpr
            intro z hz
            have he := (singles z).mp (List.mem_cons_of_mem _ hz)
            subst z
            exact (List.nodup_cons.mp nodup).1 hz
          rw [nil]
      rw [one]
      exact Protection.score_pair _ _ _ _ _

variable [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R]

omit [LT R] [LawfulOrderLT R] [OrderedRing R] in
theorem from_diameter (nodes : List V) (nd : nodes.Nodup) (all : ∀ x, x ∈ nodes)
    {edge : V → V → Prop} {d : V → V → R} {k : R} {r : Rows R V}
    (m : Metric d) (hp : ∀ h ∈ r, 0 ≤ h.1)
    (diam : ∀ xs : List V, xs.Nodup → ∀ x ∈ xs, ∀ y ∈ xs, d x y ≤ value k r xs)
    (tight : ∀ x y, edge x y → x ≠ y → Tight d k r x y) :
    Certificate nodes r (lam k r) edge d := by
  have nd' : ∀ s T, (s :: others nodes s T).Nodup := by
    intro s T
    exact List.nodup_cons.mpr ⟨by simp [mem_others],nd.filter _⟩
  refine ⟨hp,m.nonneg,?_,?_,?_⟩
  · intro s t T ht
    rw [balance nodes all]
    apply diam _ (nd' s T) _ List.mem_cons_self
    by_cases h : t = s
    · exact List.mem_cons.mpr (.inl h)
    · exact List.mem_cons_of_mem _ (mem_others.mpr ⟨all _,h,ht⟩)
  · intro s T
    rw [balance nodes all]
    exact Std.le_trans (m.nonneg s s) (diam _ (nd' s T) _ List.mem_cons_self _ List.mem_cons_self)
  · intro u v e
    rw [singleton nodes nd all]
    split
    · subst v; exact (m.diag u).symm
    · next h => exact tight u v e h

theorem joint_bound (nodes : List V) (nd : nodes.Nodup) (all : ∀ x, x ∈ nodes)
    {edge : V → V → Prop} {d : V → V → R} {k : R} {r : Rows R V}
    (m : Metric d) (j : Joint d (fun _ => True) edge k r) :
    DisclosureBound d (potential nodes r (lam k r)) :=
  disclosureBound (from_diameter nodes nd all m j.weights
    (fun xs h => j.diameter m xs h (fun _ _ => trivial)) (fun x y e _ => j.tight x y e))

end K33e.Entropy
