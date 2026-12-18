import Contraction.LevelCuts
import Routing.Potential
import Routing.RouteCode

/-!
# Exact child bounds when two blocks cover the positive demands

Use the truncated distance from each of the two blocks. Half their sum
and half their difference are two real potentials. The sum of their
absolute increments is the larger of the original absolute increments.
Thus one family of nonnegative cuts simultaneously pays for both stars.
-/
noncomputable section
namespace PaperTools.Feedback
open NCC41.Paper.Bound

variable {g : Diagram} {a : Child ℝ}

def TwoCover (g : Diagram) (a : Child ℝ) : Prop :=
  ∃ b c, ∀ i ∈ g.ids, 0 < a.coeff i → source g a i ≠ sink g a i →
    (source g a i = b ∨ sink g a i = b) ∨ (source g a i = c ∨ sink g a i = c)

theorem Star.two (star : Star g a) : TwoCover g a := by
  obtain ⟨b,cover⟩ := star
  exact ⟨b,b,fun i hi _ _ => Or.inl (cover i hi)⟩

private theorem sum_weight (p q : List (ℝ × Bits)) (x y : ℕ) :
    cutWeight (p ++ q) x y = cutWeight p x y + cutWeight q x y := by
  induction p with
  | nil => simp [cutWeight]
  | cons c p ih =>
    rcases c with ⟨r,s⟩
    simp only [List.cons_append,cutWeight,ih,add_assoc]

private theorem identity (x y : ℝ) : |(x+y)/2| + |(x-y)/2| = max |x| |y| := by
  rw [abs_div,abs_div,abs_of_pos (show (0:ℝ) < 2 by norm_num)]
  simp only [abs_eq_max_neg,max_def]
  split_ifs <;> linarith

theorem two_cuts (vals : Finset ℕ) (f h : ℕ → ℝ) :
    ∃ cuts : List (ℝ × Bits), (∀ c ∈ cuts, 0 ≤ c.1) ∧
    ∀ x y, x ∈ vals → y ∈ vals →
      cutWeight cuts x y = max |f x - f y| |h x - h y| := by
  let u := fun i => (f i + h i)/2
  let v := fun i => (f i - h i)/2
  obtain ⟨p,nn,ep⟩ := potential_cuts (vals.image u) u
  obtain ⟨q,nq,eq⟩ := potential_cuts (vals.image v) v
  refine ⟨p ++ q, ?_, ?_⟩
  · intro c hc
    exact (List.mem_append.mp hc).elim (nn c) (nq c)
  · intro x y hx hy
    rw [sum_weight,ep x y (Finset.mem_image_of_mem _ hx) (Finset.mem_image_of_mem _ hy),
      eq x y (Finset.mem_image_of_mem _ hx) (Finset.mem_image_of_mem _ hy)]
    have e1 : u x - u y = ((f x - f y) + (h x - h y))/2 := by unfold u; ring
    have e2 : v x - v y = ((f x - f y) - (h x - h y))/2 := by unfold v; ring
    rw [e1,e2,identity]

theorem two_cover_bound (geo : Geometry g a) (lower : ExactLower g a)
    (prices : ∀ d ∈ a.dirs, 0 ≤ a.price d) (rev : Reversible g a) (cover : TwoCover g a) :
    CutPacking g a := by
  have probe : ∀ i ∈ g.ids, ∀ r, Route g a (source g a i) (sink g a i) r → a.coeff i ≤ r :=
    fun _ hi _ route => route_price geo lower hi route
  obtain ⟨b,c,hit⟩ := cover
  obtain ⟨f,fb,fl⟩ := rooted prices rev b probe
  obtain ⟨h,hc,hl⟩ := rooted prices rev c probe
  let dist := fun x y => max |f x - f y| |h x - h y|
  have cap : ∀ d ∈ a.dirs, dist (orig g a d) (dest g a d) ≤ a.price d :=
    fun d hd => max_le (fl d hd) (hl d hd)
  have cov : ∀ i ∈ g.ids, a.coeff i ≤ dist (source g a i) (sink g a i) := by
    intro i hi
    rcases le_or_gt (a.coeff i) 0 with le | pos
    · exact le.trans ((abs_nonneg _).trans (le_max_left _ _))
    have sep : source g a i ≠ sink g a i := by
      intro same
      exact pos.not_ge (probe i hi 0 (by rw [same]; exact .nil))
    rcases hit i hi pos sep with left | right
    · exact (fb i hi left).trans (le_max_left _ _)
    · exact (hc i hi right).trans (le_max_right _ _)
  let names := (g.ids.map (source g a) ++ g.ids.map (sink g a)) ++
    (a.dirs.map (orig g a) ++ a.dirs.map (dest g a))
  obtain ⟨cs,ok,cost⟩ := two_cuts names.toFinset f h
  have cost' (x y : ℕ) (hx : x ∈ names) (hy : y ∈ names) :
      cutWeight cs x y = dist x y :=
    cost x y (List.mem_toFinset.mpr hx) (List.mem_toFinset.mpr hy)
  refine ⟨cs,ok,?_,?_⟩
  · intro i hi
    apply le_trans (cov i hi)
    apply le_of_eq
    symm
    apply cost'
    · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨i,hi,rfl⟩))
    · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨i,hi,rfl⟩))
  · intro d hd
    apply le_trans _ (cap d hd)
    apply le_of_eq
    apply cost'
    · exact List.mem_append_right _ (List.mem_append_left _ (List.mem_map.mpr ⟨d,hd,rfl⟩))
    · exact List.mem_append_right _ (List.mem_append_right _ (List.mem_map.mpr ⟨d,hd,rfl⟩))


#print axioms two_cuts
#print axioms two_cover_bound
end PaperTools.Feedback
