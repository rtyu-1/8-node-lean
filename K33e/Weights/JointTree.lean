import K33e.Weights.Assembly

/-! Closure of simultaneous protection under finite trees of tight edge sums. -/
namespace K33e.Protection
open Lean.Grind Std Point
noncomputable section
open Classical

variable {V R : Type} {S T : V → Prop} {E G : V → V → Prop} {u v x y : V}
  {d : V → V → R} {k l : R} {r s : Rows R V} {a b t : List (Point V R)}

theorem divide {A : Type} (P Q : A → Prop) (t : List A) (ok : ∀ x ∈ t, P x ∨ Q x) :
    ∃ a b, t.Perm (a ++ b) ∧ (∀ x ∈ a, P x) ∧ (∀ y ∈ b, Q y) := by
  induction t with
  | nil => exact ⟨[], [], .nil, by simp, by simp⟩
  | cons x t ih =>
    obtain ⟨hx, ht⟩ := List.forall_mem_cons.mp ok
    obtain ⟨a, b, perm, left, right⟩ := ih ht
    rcases hx with p|q
    · exact ⟨x :: a, b, perm.cons _, List.forall_mem_cons.mpr ⟨p, left⟩, right⟩
    · exact ⟨a, x :: b, (perm.cons _).trans List.perm_middle.symm, left,
        List.forall_mem_cons.mpr ⟨q, right⟩⟩

variable [CommRing R] [LE R]

theorem Patch.divide_test (h : Patch d S T E G u v)
    (nd : t.Nodup) (ok : ∀ p ∈ t, Allowed d (fun x => S x ∨ T x) (fun x y => E x y ∨ G x y) p) :
    ∃ i j a b, t.Perm (poles u v i j ++ (a ++ b)) ∧
      Private d S E u v a ∧ Private d T G u v b := by
  have pull (z : V) (s : List (Point V R)) (n : s.Nodup) :
      ∃ i a, s.Perm (flag z i ++ a) ∧ old z ∉ a := by
    by_cases hz : old z ∈ s
    · have p := List.perm_cons_erase hz
      exact ⟨true, s.erase (old z), p, (List.nodup_cons.mp (p.nodup n)).1⟩
    · exact ⟨false, s, .refl _, hz⟩
  obtain ⟨i, c, hc, nu⟩ := pull u t nd
  have nc := (List.nodup_append.mp (hc.nodup nd)).2.1
  obtain ⟨j, f, hf, nv⟩ := pull v c nc
  have inc : ∀ p ∈ f, p ∈ c := fun p hp => hf.mem_iff.mpr (List.mem_append.mpr (.inr hp))
  have good : ∀ p ∈ f, Allowed d S E p ∨ Allowed d T G p := by
    intro p hp
    have op := ok p (hc.mem_iff.mpr (List.mem_append.mpr (.inr (inc p hp))))
    cases p with
    | old x => exact op
    | probe id x y z =>
      obtain ⟨_, _, e|g, rest⟩ := op
      · obtain ⟨sx, sy, _⟩ := h.insideL _ _ e
        exact .inl ⟨sx, sy, e, rest⟩
      · obtain ⟨tx, ty, _⟩ := h.insideR _ _ g
        exact .inr ⟨tx, ty, g, rest⟩
  obtain ⟨a, b, p, ha, hb⟩ := divide _ _ f good
  have nf := (List.nodup_append.mp (hf.nodup nc)).2.1
  obtain ⟨na, nb, _⟩ := List.nodup_append.mp (p.nodup nf)
  have hu : old u ∉ a ++ b := fun z => nu (inc _ (p.mem_iff.mpr z))
  have hv : old v ∉ a ++ b := fun z => nv (p.mem_iff.mpr z)
  simp only [List.mem_append, _root_.not_or] at hu hv
  refine ⟨i, j, a, b, ?_, ⟨na, ha, hu.1, hv.1⟩, ⟨nb, hb, hu.2, hv.2⟩⟩
  rw [poles, List.append_assoc]
  exact hc.trans ((List.Perm.refl _).append (hf.trans ((List.Perm.refl _).append p)))

theorem Pays.perm (h : Pays d k r a) (e : a.Perm b) : Pays d k r b := by
  unfold Pays
  rw [← score_perm d k r e]
  constructor
  · exact fun ne => h.1 (fun eq => ne (List.perm_nil.mp (eq ▸ e.symm)))
  · exact fun x hx y hy => h.2 x (e.mem_iff.mpr hx) y (e.mem_iff.mpr hy)

theorem Pays.same (h : Pays d k r a) (eq : score d l s a = score d k r a) :
    Pays d l s a := by
  unfold Pays
  rw [eq]
  exact h

variable [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R]

/-- Either direction of a mixed pair is bounded by the same two routes. -/
theorem Patch.mixed (h : Patch d S T E G u v) (m : Metric d) (half : Halves R)
    (left : Joint d S E k r) (right : Joint d T G l s)
    (ha : Private d S E u v a) (hb : Private d T G u v b)
    (i j : Bool) {p q} (hp : p ∈ a) (hq : q ∈ b) :
    let z := score d (k + l - d u v) (amalgamate S T u v r s) (poles u v i j ++ (a ++ b))
    score d k r (poles u v i j ++ a) ≤ z ∧ score d l s (poles u v i j ++ b) ≤ z ∧
    dist d p q ≤ z ∧ dist d q p ≤ z := by
  have tl := left.tight _ _ h.left.edge
  have tr := right.tight _ _ h.right.edge
  have qa := unhit_nonneg r u v (poles u v i j ++ a) left.weights
  have qb := unhit_nonneg s u v (poles u v i j ++ b) right.weights
  have hl := m.nonneg u v
  have au := travel_nonneg m (ha.ok _ hp) u
  have av := travel_nonneg m (ha.ok _ hp) v
  have bu := travel_nonneg m (hb.ok _ hq) u
  have bv := travel_nonneg m (hb.ok _ hq) v
  have du := dist_via m p q u
  have dv := dist_via m p q v
  have du' := dist_via m q p u
  have dv' := dist_via m q p v
  obtain ⟨a₀, a₁, a₂, a₃, a₄, a₅⟩ := left.protected m half h.left ha hp
  obtain ⟨b₀, b₁, b₂, b₃, b₄, b₅⟩ := right.protected m half h.right hb hq
  dsimp only
  rw [h.join_score ha hb tl tr, bonus, bonus, if_neg (List.ne_nil_of_mem hp),
    if_neg (List.ne_nil_of_mem hq)]
  cases i <;> cases j <;> simp [poles, flag, offset] at qa qb ⊢ <;> grind only

theorem Patch.pays (h : Patch d S T E G u v) (m : Metric d) (half : Halves R)
    (left : Joint d S E k r) (right : Joint d T G l s)
    (ha : Private d S E u v a) (hb : Private d T G u v b) (i j : Bool) :
    Pays d (k + l - d u v) (amalgamate S T u v r s) (poles u v i j ++ (a ++ b)) := by
  have tl := left.tight _ _ h.left.edge
  have tr := right.tight _ _ h.right.edge
  have pa := ha.test h.left left i j
  have pb := hb.test h.right right i j
  by_cases na : a = []
  · rw [na, List.nil_append]
    by_cases ne : poles u v i j ++ b = []
    · rw [ne]; simp [Pays]
    exact pb.same (h.restrict_right hb tl tr i j ne)
  by_cases nb : b = []
  · rw [nb, List.append_nil]
    have ne : poles u v i j ++ a ≠ [] := by simp [na]
    exact pa.same (h.restrict_left ha tl tr i j ne)
  obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil a na
  obtain ⟨q, hq⟩ := List.exists_mem_of_ne_nil b nb
  have heights := h.mixed m half left right ha hb i j hp hq
  obtain ⟨le₁, le₂, _⟩ := heights
  constructor
  · intro _
    have nn := pa.1 (by simp [na])
    grind only
  · intro x hx y hy ne
    simp only [List.mem_append] at hx hy
    by_cases xa : x ∈ poles u v i j ++ a
    · by_cases ya : y ∈ poles u v i j ++ a
      · have := pa.2 _ xa _ ya ne; grind only
      have yb : y ∈ b := by simp only [List.mem_append] at ya; grind only
      rcases List.mem_append.mp xa with hh|hh
      · have := pb.2 _ (List.mem_append.mpr (.inl hh)) _ (List.mem_append.mpr (.inr yb)) ne
        grind only
      · exact (h.mixed m half left right ha hb i j hh yb).2.2.1
    · have xb : x ∈ b := by simp only [List.mem_append] at xa; grind only
      by_cases yb : y ∈ poles u v i j ++ b
      · have := pb.2 _ (List.mem_append.mpr (.inr xb)) _ yb ne; grind only
      have ya : y ∈ a := by simp only [List.mem_append] at yb; grind only
      exact (h.mixed m half left right ha hb i j ya xb).2.2.2

/-- Joint protection of the union of the marked edges (cor:joint). -/
theorem Patch.joint (h : Patch d S T E G u v) (m : Metric d) (half : Halves R)
    (left : Joint d S E k r) (right : Joint d T G l s) :
    Joint d (fun x => S x ∨ T x) (fun x y => E x y ∨ G x y)
      (k + l - d u v) (amalgamate S T u v r s) := by
  have tl := left.tight _ _ h.left.edge
  have tr := right.tight _ _ h.right.edge
  constructor
  · intro row hr
    rcases List.mem_append.mp hr with hr|hr
    · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hr
      exact left.weights g hg
    · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hr
      exact right.weights g hg
  · intro z hz
    by_cases hs : S z
    · have cl := left.corrections z hs
      by_cases ht : T z
      · rw [lam_common _ _ _ _ _ _ _ _ _ hs ht]
        have cr := right.corrections z ht
        have := m.nonneg u v
        grind only
      · rw [lam_left tr _ _ hs ht]
        exact cl
    · have ht := hz.resolve_left hs
      rw [lam_right tl _ _ ht hs]
      exact right.corrections _ ht
  · rintro x y (e|g)
    · obtain ⟨hx, hy, ne⟩ := h.insideL x y e
      exact h.tight_left tr hx hy ne (left.tight _ _ e)
    · obtain ⟨hx, hy, ne⟩ := h.insideR x y g
      exact h.tight_right tl hx hy ne (right.tight _ _ g)
  · intro t nd ok
    obtain ⟨i, j, a, b, p, ha, hb⟩ := h.divide_test nd ok
    exact (h.pays m half left right ha hb i j).perm p.symm

/-- A finite assembly plan. Each internal node chooses its own seam. The
indices record the actual weights and the actual marked edges at the root.
The leaf predicate can specify any collection of base cases. -/
inductive Tree (d : V → V → R)
    (Leaf : (V → Prop) → (V → V → Prop) → R → Rows R V → Prop) :
    (V → Prop) → (V → V → Prop) → R → Rows R V → Prop where
  | leaf {S E k r} : Leaf S E k r → Tree d Leaf S E k r
  | join {S T E G u v k l r s} : Patch d S T E G u v →
      Tree d Leaf S E k r → Tree d Leaf T G l s →
      Tree d Leaf (fun x => S x ∨ T x) (fun x y => E x y ∨ G x y)
        (k + l - d u v) (amalgamate S T u v r s)

theorem Tree.joint {Leaf : (V → Prop) → (V → V → Prop) → R → Rows R V → Prop}
    (tree : Tree d Leaf S E k r) (m : Metric d) (half : Halves R)
    (base : ∀ ⦃A F a q⦄, Leaf A F a q → Joint d A F a q) : Joint d S E k r := by
  induction tree with
  | leaf h => exact base h
  | join patch _ _ ih₁ ih₂ => exact patch.joint m half ih₁ ih₂

theorem Tree.diameter {Leaf : (V → Prop) → (V → V → Prop) → R → Rows R V → Prop}
    (tree : Tree d Leaf S E k r) (m : Metric d) (half : Halves R)
    (base : ∀ ⦃A F a q⦄, Leaf A F a q → Joint d A F a q)
    (xs : List V) (nd : xs.Nodup) (sub : ∀ z ∈ xs, S z) (hx : x ∈ xs) (hy : y ∈ xs) :
    d x y ≤ value k r xs :=
  (tree.joint m half base).diameter m xs nd sub x hx y hy

end
end K33e.Protection
