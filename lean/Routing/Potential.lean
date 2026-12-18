import Simulation.ExactInput

/-!
# A common potential for star demands

A route can be traversed in reverse with the same price. Measure the
distance from the common terminal, truncating it by a constant that
dominates every demand coefficient. This is finite even for blocks in
components disjoint from the center. No minimum route is assumed.
-/

noncomputable section
namespace PaperTools.Feedback
open NCC41.Paper.Bound

variable {g : Diagram} {a : Child ℝ}

theorem Route.concatenate {u v w : ℕ} {p q : ℝ}
    (first : Route g a u v p) (last : Route g a v w q) :
    Route g a u w (p + q) := by
  induction last with
  | nil => rw [add_zero]; exact first
  | step d hd start _ ih =>
    rw [← add_assoc]
    exact Route.step d hd start ih

theorem Route.reversed {u v : ℕ} {p : ℝ} (path : Route g a u v p)
    (rev : Reversible g a) : Route g a v u p := by
  induction path with
  | nil => exact .nil
  | @step x r d hd start _ ih =>
    obtain ⟨e,he,eo,ed,ep⟩ := rev d hd
    have back := Route.step e he eo (.nil : Route g a (dest g a d) (dest g a d) 0)
    rw [ed,start,ep,zero_add] at back
    rw [add_comm]
    exact back.concatenate ih

theorem Route.price_nonneg {u v : ℕ} {p : ℝ} (path : Route g a u v p)
    (prices : ∀ d ∈ a.dirs, 0 ≤ a.price d) : 0 ≤ p := by
  induction path with
  | nil => exact le_rfl
  | step d hd _ _ ih => exact add_nonneg ih (prices d hd)

/-- A potential on all blocks, including those outside the component
of the common terminal. The route tests need only hold for the listed
sessions and are imposed in the actual direction of each session. -/
theorem rooted (prices : ∀ d ∈ a.dirs, 0 ≤ a.price d)
    (rev : Reversible g a) (b : ℕ)
    (probe : ∀ i ∈ g.ids, ∀ r, Route g a (source g a i) (sink g a i) r → a.coeff i ≤ r) :
    ∃ f : ℕ → ℝ, (∀ i ∈ g.ids, source g a i = b ∨ sink g a i = b → a.coeff i ≤ |f (source g a i) - f (sink g a i)|) ∧
      (∀ d ∈ a.dirs, |f (orig g a d) - f (dest g a d)| ≤ a.price d) := by
  let M := ∑ i ∈ g.ids.toFinset, |a.coeff i|
  have mp : 0 ≤ M := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have cap (i : ℕ) (hi : i ∈ g.ids) : a.coeff i ≤ M := by
    apply le_trans (le_abs_self _)
    exact Finset.single_le_sum (f := fun j => |a.coeff j|) (fun _ _ => abs_nonneg _)
      (List.mem_toFinset.mpr hi)
  let costs := fun x : ℕ => {r : ℝ | r = M ∨ Route g a b x r}
  let f := fun x : ℕ => sInf (costs x)
  have ne (x : ℕ) : (costs x).Nonempty := ⟨M,Or.inl rfl⟩
  have lb (x : ℕ) : ∀ r ∈ costs x, 0 ≤ r := by
    rintro r (rfl | path)
    · exact mp
    · exact path.price_nonneg prices
  have bd (x : ℕ) : BddBelow (costs x) := ⟨0,fun _ h => lb x _ h⟩
  have root : f b = 0 := le_antisymm (csInf_le (bd b) (show (0 : ℝ) ∈ costs b from
    Or.inr Route.nil)) (le_csInf (ne b) (lb b))
  have step (d : ℕ) (hd : d ∈ a.dirs) :
      f (dest g a d) ≤ f (orig g a d) + a.price d := by
    apply sub_le_iff_le_add.mp
    apply le_csInf (ne (orig g a d))
    rintro r (h | path)
    · rw [h]
      apply le_trans (sub_le_self _ (prices d hd))
      exact csInf_le (bd _) (Or.inl rfl)
    · apply sub_le_iff_le_add.mpr
      exact csInf_le (bd _) (Or.inr (Route.step d hd rfl path))
  refine ⟨f,?_,?_⟩
  · intro i hi center
    rcases center with src | dst
    · rw [src,root,zero_sub,abs_neg]
      apply le_trans _ (le_abs_self _)
      apply le_csInf (ne (sink g a i))
      rintro r (h | path)
      · rw [h]; exact cap i hi
      · apply probe i hi
        rw [src]
        exact path
    · rw [dst,root,sub_zero]
      apply le_trans _ (le_abs_self _)
      apply le_csInf (ne (source g a i))
      rintro r (h | path)
      · rw [h]; exact cap i hi
      · apply probe i hi
        rw [dst]
        exact path.reversed rev
  · intro d hd
    obtain ⟨e,he,eo,ed,ep⟩ := rev d hd
    have back := step e he
    rw [eo,ed,ep] at back
    rw [abs_le]
    constructor <;> linarith only [step d hd, back]


theorem potential (prices : ∀ d ∈ a.dirs, 0 ≤ a.price d)
    (rev : Reversible g a) (star : Star g a)
    (probe : ∀ i ∈ g.ids, ∀ r, Route g a (source g a i) (sink g a i) r → a.coeff i ≤ r) :
    ∃ f : ℕ → ℝ, (∀ i ∈ g.ids, a.coeff i ≤ |f (source g a i) - f (sink g a i)|) ∧
      (∀ d ∈ a.dirs, |f (orig g a d) - f (dest g a d)| ≤ a.price d) := by
  obtain ⟨b,center⟩ := star
  obtain ⟨f,low,cap⟩ := rooted prices rev b probe
  exact ⟨f,fun i hi => low i hi (center i hi),cap⟩

#print axioms rooted
#print axioms potential

end PaperTools.Feedback
end
