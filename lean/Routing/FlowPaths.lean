import Routing.Flow

/-!
# Simple paths and symmetric edge capacities

A path is indexed by its set of physical edge names. Its witness orders
those edges from source to sink with no repeated vertex. Parallel edges
have different names. Reversing a traversal does not change the edge
charged by the capacity constraint.

To decompose one signed flow, orient its nonzero edges by the flow sign.
The set of vertices reaching the sink is closed under positive predecessor
edges. Testing the flow against the outside indicator gives a positive
path. Subtract its bottleneck and iterate on the number of nonzero edges.
Residual circulations incur no charge in the resulting path allocation.
-/
noncomputable section
open scoped Classical
open Finset
namespace PaperTools.Flow

variable {V I E : Type}

/-- Ordered simple path with vertex set S and edge set P. Each step adds
a fresh vertex at the beginning. The trivial path uses no edges. -/
inductive Chain (a b : E → V) : V → V → Finset V → Finset E → Prop
  | stop (t : V) : Chain a b t t {t} ∅
  | step (e : E) {t : V} {S : Finset V} {P : Finset E} (tail : Chain a b (b e) t S P)
      (fresh : a e ∉ S) : Chain a b (a e) t (insert (a e) S) (insert e P)

/-- The two endpoint maps may be oriented independently on each edge. -/
def Simple (a b : E → V) (s t : V) (P : Finset E) : Prop :=
  ∃ (u v : E → V) (S : Finset V),
    (∀ e, (u e = a e ∧ v e = b e) ∨ (u e = b e ∧ v e = a e)) ∧
    Chain u v s t S P

variable {a b : E → V} {s t : V} {P : Finset E} {S : Finset V}

namespace Chain

theorem vertices (h : Chain a b s t S P) (d : E) (hd : d ∈ P) : a d ∈ S := by
  induction h with
  | stop => simp at hd
  | step e tail fresh ih =>
    rcases mem_insert.mp hd with eq | hh
    · subst d; exact mem_insert_self _ _
    · exact mem_insert_of_mem (ih hh)

theorem telescope (h : Chain a b s t S P) (p : V → ℝ) :
    ∑ e ∈ P, (p (a e) - p (b e)) = p s - p t := by
  induction h with
  | stop => simp
  | step e tail fresh ih =>
    rw [sum_insert (fun he => fresh (tail.vertices e he)),ih]
    ring

theorem length (h : Chain a b s t S P) {d : V → V → ℝ} (hd : Price d) :
    d s t ≤ ∑ e ∈ P, d (a e) (b e) := by
  induction h with
  | stop => simp [hd.diag]
  | step e tail fresh ih =>
    rw [sum_insert (fun he => fresh (tail.vertices e he))]
    exact (hd.triangle _ _ _).trans (add_le_add le_rfl ih)

def Can (a b : E → V) (live : E → Prop) (s t : V) : Prop :=
  ∃ (S : Finset V) (P : Finset E), Chain a b s t S P ∧ ∀ e ∈ P, live e

variable {live : E → Prop}

theorem Can.refl (a b : E → V) (live : E → Prop) (t : V) : Can a b live t t :=
  ⟨_,_,.stop t,by simp⟩

theorem suffix (h : Chain a b s t S P) (ok : ∀ e ∈ P, live e) {w : V} (hw : w ∈ S) :
    Can a b live w t := by
  induction h with
  | stop =>
    obtain rfl := mem_singleton.mp hw
    exact Can.refl _ _ _ _
  | step e tail fresh ih =>
    rcases mem_insert.mp hw with rfl | hw
    · exact ⟨_,_,.step e tail fresh,ok⟩
    · exact ih (fun x hx => ok x (mem_insert_of_mem hx)) hw

theorem Can.prev (e : E) (he : live e) (tail : Can a b live (b e) t) :
    Can a b live (a e) t := by
  obtain ⟨S,P,h,ok⟩ := tail
  by_cases seen : a e ∈ S
  · exact h.suffix ok seen
  refine ⟨_,_,.step e h seen,?_⟩
  intro d hd
  rcases mem_insert.mp hd with rfl | mem
  · exact he
  · exact ok _ mem

end Chain

theorem Simple.bound (h : Simple a b s t P) {d : V → V → ℝ} (hd : Price d) :
    d s t ≤ ∑ e ∈ P, d (a e) (b e) := by
  obtain ⟨u,v,S,ends,path⟩ := h
  refine (path.length hd).trans_eq (sum_congr rfl ?_)
  intro e _
  rcases ends e with ⟨x,y⟩ | ⟨x,y⟩
  · rw [x,y]
  · rw [x,y,hd.symm]

namespace PathSplit

def start (a b : E → V) (f : E → ℝ) (e : E) := if 0 ≤ f e then a e else b e

variable [Fintype E] {f : E → ℝ} {r : ℝ}

/-- A weak form of flow conservation. Testing with indicator functions
recovers each individual vertex equation. -/
def Balance (a b : E → V) (s t : V) (f : E → ℝ) (r : ℝ) : Prop :=
  ∀ p : V → ℝ, ∑ e, f e * (p (a e) - p (b e)) = r * (p s - p t)

theorem path (h : Balance a b s t f r) (pos : 0 < r) :
    Chain.Can (start a b f) (start b a f) (fun e => f e ≠ 0) s t := by
  let R := fun x => Chain.Can (start a b f) (start b a f) (fun e => f e ≠ 0) x t
  let p : V → ℝ := fun x => if R x then 0 else 1
  by_contra bad
  have neg : ∑ e, f e * (p (a e) - p (b e)) ≤ 0 := by
    apply sum_nonpos
    intro e _
    by_cases zero : f e = 0
    · simp [zero]
    have prev : R (start b a f e) → R (start a b f e) := Chain.Can.prev e zero
    by_cases sign : 0 ≤ f e
    · simp only [start,if_pos sign] at prev
      apply mul_nonpos_of_nonneg_of_nonpos sign
      by_cases hb : R (b e)
      · simp [p,hb,prev hb]
      · simp [p,hb]; split <;> norm_num
    · simp only [start,if_neg sign] at prev
      apply mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge sign)
      by_cases ha : R (a e)
      · simp [p,ha,prev ha]
      · simp [p,ha]; split <;> norm_num
  have hs : ¬ R s := bad
  have ht : R t := Chain.Can.refl _ _ _ _
  rw [h p] at neg
  exact pos.not_ge (by simpa [p,hs,ht] using neg)

def signed (f : E → ℝ) (P : Finset E) (x : ℝ) (e : E) :=
  if e ∈ P then (if 0 ≤ f e then x else -x) else 0

omit [Fintype E] in
theorem residual (f : E → ℝ) (P : Finset E) (x : ℝ) (cap : ∀ e ∈ P, x ≤ |f e|) (e : E) :
    |f e - signed f P x e| + (if e ∈ P then x else 0) = |f e| := by
  by_cases mem : e ∈ P
  · specialize cap e mem
    by_cases sign : 0 ≤ f e
    · rw [abs_of_nonneg sign] at cap
      rw [signed,if_pos mem,if_pos sign,if_pos mem,
        abs_of_nonneg (sub_nonneg.mpr cap),abs_of_nonneg sign,sub_add_cancel]
    · have neg := le_of_not_ge sign
      rw [abs_of_nonpos neg] at cap
      rw [signed,if_pos mem,if_neg sign,if_pos mem,abs_of_nonpos (by linarith),
        abs_of_nonpos neg]
      ring
  · simp [signed,mem]

theorem reduced (h : Balance a b s t f r)
    (walk : Chain (start a b f) (start b a f) s t S P) (x : ℝ) :
    Balance a b s t (fun e => f e - signed f P x e) (r-x) := by
  intro p
  simp only [sub_mul,sum_sub_distrib,h p]
  congr 1
  rw [← walk.telescope p,mul_sum]
  calc
    _ = ∑ e, if e ∈ P then x * (p (start a b f e) - p (start b a f e)) else 0 := by
      apply sum_congr rfl
      intro e _
      by_cases mem : e ∈ P
      · by_cases sign : 0 ≤ f e
        · simp [start,signed,mem,sign]
        · simp [start,signed,mem,sign]; ring
      · simp [signed,mem]
    _ = _ := by rw [← sum_filter]; simp

def Used (f : E → ℝ) := univ.filter (fun e => f e ≠ 0)

theorem bottleneck (hr : 0 < r) (live : ∀ e ∈ P, f e ≠ 0) :
    ∃ x : ℝ, 0 < x ∧ x ≤ r ∧ (∀ e ∈ P, x ≤ |f e|) ∧
      (x = r ∨ (Used (fun e => f e - signed f P x e)).card < (Used f).card) := by
  by_cases enough : ∀ e ∈ P, r ≤ |f e|
  · exact ⟨r,hr,le_rfl,enough,.inl rfl⟩
  push_neg at enough
  obtain ⟨d,hd,small⟩ := enough
  obtain ⟨k,hk,lo⟩ := exists_min_image P (fun e => |f e|) ⟨d,hd⟩
  have pos := abs_pos.mpr (live k hk)
  refine ⟨|f k|,pos,(lo d hd).trans small.le,lo,.inr (card_lt_card ?_)⟩
  let g := fun e => f e - signed f P |f k| e
  have sub : Used g ⊆ Used f := by
    intro e mem
    have ne := (mem_filter.mp mem).2
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    by_cases inside : e ∈ P
    · exact live e inside
    · simpa [g,signed,inside] using ne
  apply (ssubset_iff_of_subset sub).mpr
  refine ⟨k,mem_filter.mpr ⟨mem_univ _,live k hk⟩,?_⟩
  intro mem
  have dif := residual f P |f k| lo k
  rw [if_pos hk] at dif
  exact (mem_filter.mp mem).2 (abs_eq_zero.mp (by linarith only [dif]))

def Load (x : Finset E → ℝ) (e : E) := ∑ P, if e ∈ P then x P else 0

/-- A decomposition uses only simple paths and may drop cycles. -/
def Split (a b : E → V) (s t : V) (f : E → ℝ) (r : ℝ) : Prop :=
  ∃ x : Finset E → ℝ, (∀ P, 0 ≤ x P) ∧
    (∀ P, 0 < x P → Simple a b s t P) ∧ (∑ P, x P) = r ∧ ∀ e, Load x e ≤ |f e|

theorem empty (a b : E → V) (s t : V) (f : E → ℝ) : Split a b s t f 0 := by
  exact ⟨fun _ => 0,fun _ => le_rfl,by simp,by simp,by simp [Load,abs_nonneg]⟩

theorem add (x : ℝ) (pos : 0 < x) (cap : ∀ e ∈ P, x ≤ |f e|)
    (walk : Chain (start a b f) (start b a f) s t S P)
    (h : Split a b s t (fun e => f e - signed f P x e) (r-x)) :
    Split a b s t f r := by
  obtain ⟨y,nn,simple,total,fit⟩ := h
  refine ⟨fun Q => y Q + if Q = P then x else 0,?_,?_,?_,?_⟩
  · intro Q
    exact add_nonneg (nn Q) (by split <;> first | exact pos.le | exact le_rfl)
  · intro Q hx
    by_cases eq : Q = P
    · subst Q
      refine ⟨_,_,_,?_,walk⟩
      intro e
      by_cases sign : 0 ≤ f e <;> simp [start,sign]
    · exact simple Q (by simpa [eq] using hx)
  · rw [sum_add_distrib,total]
    simp
  · intro e
    refine le_trans ?_ (le_of_eq (residual f P x cap e))
    rw [Load]
    have term (Q : Finset E) :
        (if e ∈ Q then y Q + if Q = P then x else 0 else 0) =
        (if e ∈ Q then y Q else 0) + if Q = P then (if e ∈ P then x else 0) else 0 := by
      by_cases eq : Q = P <;> simp [eq]
      split <;> simp
    simp only [term,sum_add_distrib,Fintype.sum_ite_eq']
    exact add_le_add (fit e) le_rfl

theorem split_flow (h : Balance a b s t f r) (hr : 0 ≤ r) : Split a b s t f r := by
  generalize hnum : (Used f).card = n
  induction n using Nat.strong_induction_on generalizing r f with
  | h n ih =>
    rcases hr.eq_or_lt with eq | pos
    · rw [← eq]; exact empty _ _ _ _ _
    obtain ⟨S,P,walk,live⟩ := path h pos
    obtain ⟨x,positive,le,cap,step⟩ := bottleneck pos live
    apply add x positive cap walk
    rcases step with eq | fewer
    · rw [eq,sub_self]; exact empty _ _ _ _ _
    · exact ih _ (fewer.trans_eq hnum) (reduced h walk x) (sub_nonneg.mpr le) rfl

end PathSplit

section Multi
open PathSplit
variable [Fintype V] [Fintype I] [Fintype E]
    {s t : I → V} {r : I → ℝ} {c : E → ℝ}

private def probe (i : I) (p : V → ℝ) : (I → V → ℝ) →ₗ[ℝ] ℝ where
  toFun x := ∑ v, x i v * p v
  map_add' _ _ := by simp only [Pi.add_apply,add_mul,sum_add_distrib]
  map_smul' _ _ := by simp only [Pi.smul_apply,smul_eq_mul,mul_assoc,mul_sum,RingHom.id_apply]

omit [Fintype I] in
private theorem probe_point (i j : I) (p : V → ℝ) (u : V) :
    probe i p (point j u) = if i = j then p u else 0 := by
  change ∑ v, point j u i v * p v = _
  by_cases h : i = j <;> simp [point,h]

private theorem balances {f : E → I → ℝ} (eq : net a b f = supply s t r) (i : I) :
    Balance a b (s i) (t i) (fun e => f e i) (r i) := by
  intro p
  have q := congrArg (probe i p) eq
  simp only [net,supply,map_sum,map_smul,smul_eq_mul,map_sub,probe_point] at q
  have term (j : I) (x : ℝ) (u v : V) :
      x * ((if i = j then p u else 0) - (if i = j then p v else 0)) =
        if i = j then x * (p u - p v) else 0 := by
    split <;> simp
  simpa only [term,Fintype.sum_ite_eq] using q

/-- Nonnegative path rates per session. Nonsimple edge sets have zero
weight. The sum of its path rates realizes each requested rate exactly. -/
def PathRoutes (s t : I → V) (a b : E → V) (r : I → ℝ) (c : E → ℝ) : Prop :=
  ∃ x : I → Finset E → ℝ, (∀ i P, 0 ≤ x i P) ∧
    (∀ i P, 0 < x i P → Simple a b (s i) (t i) P) ∧
    (∀ i, ∑ P, x i P = r i) ∧ ∀ e, ∑ i, Load (x i) e ≤ c e

theorem Routes.paths (h : Routes s t a b r c) (hr : ∀ i, 0 ≤ r i) :
    PathRoutes s t a b r c := by
  obtain ⟨f,hf,eq⟩ := h
  choose x nn live total fit using fun i => split_flow (balances eq i) (hr i)
  exact ⟨x,nn,live,total,fun e => (sum_le_sum fun i _ => fit i e).trans (hf e)⟩

omit [Fintype V] in
theorem PathRoutes.bound (h : PathRoutes s t a b r c) (d : V → V → ℝ) (hd : Price d) :
    ∑ i, d (s i) (t i) * r i ≤ ∑ e, d (a e) (b e) * c e := by
  obtain ⟨x,nn,live,total,fit⟩ := h
  have one (i : I) : d (s i) (t i) * r i ≤ ∑ e, d (a e) (b e) * Load (x i) e := by
    rw [← total i,mul_sum]
    simp only [Load,mul_sum]
    rw [sum_comm (s := (univ : Finset E))]
    apply sum_le_sum
    intro P _
    simp only [mul_ite,mul_zero,sum_ite_mem,univ_inter,← sum_mul]
    rcases (nn i P).eq_or_lt with eq | pos
    · simp [← eq]
    · exact mul_le_mul_of_nonneg_right ((live i P pos).bound hd) pos.le
  refine (sum_le_sum (fun i _ => one i)).trans ?_
  rw [sum_comm]
  exact sum_le_sum fun e _ => by
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (fit e) (hd.nonneg _ _)

theorem route_paths_iff (hr : ∀ i, 0 ≤ r i) (hc : ∀ e, 0 ≤ c e) :
    Routes s t a b r c ↔ PathRoutes s t a b r c :=
  ⟨fun h => h.paths hr,fun h => route _ _ _ _ _ _ hr hc h.bound⟩

end Multi
end PaperTools.Flow
