import Simulation.ExactInput
import Mathlib.Data.Finset.Max

/-!
# A potential gives a fractional packing of cuts

Compute one cut for each gap between consecutive attained values. The
induction collapses the top level to its predecessor and assigns exactly
their difference to the cut of the former top level. Ties need no extra cut.
-/
noncomputable section
namespace PaperTools.Feedback
open NCC41.Paper.Bound

theorem potential_cuts (vals : Finset ℝ) (f : ℕ → ℝ) :
    ∃ cs : List (ℝ × Bits), (∀ c ∈ cs, 0 ≤ c.1) ∧
      ∀ x y, f x ∈ vals → f y ∈ vals → cutWeight cs x y = |f x - f y| := by
  induction vals using Finset.induction_on_max generalizing f with
  | h0 => exact ⟨[],by simp,by simp⟩
  | step a s top ih =>
    by_cases hs : s.Nonempty
    · let m := s.max' hs
      have mem : m ∈ s := s.max'_mem hs
      have lt : m < a := top m mem
      let lower : ℕ → ℝ := fun x => if f x = a then m else f x
      let side : Bits := fun x => decide (f x = a)
      have in_lower (x : ℕ) (hx : f x ∈ insert a s) : lower x ∈ s := by
        unfold lower
        split
        · exact mem
        · rename_i h
          exact (Finset.mem_insert.mp hx).resolve_left h
      obtain ⟨cs,ok,cost⟩ := ih lower
      refine ⟨(a-m,side) :: cs,?_,?_⟩
      · intro c hc
        rcases List.mem_cons.mp hc with rfl | h
        · exact sub_nonneg.mpr lt.le
        · exact ok _ h
      intro x y hx hy
      rw [cutWeight,cost x y (in_lower _ hx) (in_lower _ hy)]
      by_cases ex : f x = a
      · by_cases ey : f y = a
        · simp [crosses,side,lower,ex,ey]
        · have le : f y ≤ m := Finset.le_max' s _ ((Finset.mem_insert.mp hy).resolve_left ey)
          simp only [crosses,side,lower,ex,if_neg ey,
            decide_true,decide_eq_false_iff_not.mpr ey,ne_eq,Bool.true_eq_false,not_false_eq_true,
            ↓reduceIte,mul_one,abs_of_nonneg (sub_nonneg.mpr le),
            abs_of_nonneg (sub_nonneg.mpr (le.trans lt.le))]
          ring
      · by_cases ey : f y = a
        · have le : f x ≤ m := Finset.le_max' s _ ((Finset.mem_insert.mp hx).resolve_left ex)
          simp only [crosses,side,lower,ey,if_neg ex,
            decide_true,decide_eq_false_iff_not.mpr ex,ne_eq,Bool.false_eq_true,not_false_eq_true,
            ↓reduceIte,mul_one,abs_of_nonpos (sub_nonpos.mpr le),
            abs_of_nonpos (sub_nonpos.mpr (le.trans lt.le))]
          ring
        · simp [crosses,side,lower,ex,ey]
    · have empty := Finset.not_nonempty_iff_eq_empty.mp hs
      refine ⟨[],by simp,?_⟩
      intro x y hx hy
      simp only [empty,Finset.mem_insert,Finset.notMem_empty,or_false] at hx hy
      simp [cutWeight,hx,hy]

theorem level_cuts {g : Diagram} {a : Child ℝ} (f : ℕ → ℝ)
    (cov : ∀ i ∈ g.ids, a.coeff i ≤ |f (source g a i) - f (sink g a i)|)
    (cap : ∀ d ∈ a.dirs, |f (orig g a d) - f (dest g a d)| ≤ a.price d) :
    CutPacking g a := by
  let names := (g.ids.map (source g a) ++ g.ids.map (sink g a)) ++
    (a.dirs.map (orig g a) ++ a.dirs.map (dest g a))
  obtain ⟨cs,ok,cost⟩ := potential_cuts (names.map f).toFinset f
  have cost' (x y : ℕ) (hx : x ∈ names) (hy : y ∈ names) :
      cutWeight cs x y = |f x - f y| :=
    cost x y (List.mem_toFinset.mpr (List.mem_map.mpr ⟨x,hx,rfl⟩))
      (List.mem_toFinset.mpr (List.mem_map.mpr ⟨y,hy,rfl⟩))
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

#print axioms potential_cuts
#print axioms level_cuts
end PaperTools.Feedback
