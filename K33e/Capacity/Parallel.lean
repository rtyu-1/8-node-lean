import K33e.Capacity.Lift
import K33e.Routing.Limit

/-! Parallel composition uses independent samples, disjoint labels, and
a concatenated schedule. Error probabilities are preserved session by session. -/
noncomputable section
namespace K33e.Capacity
open Probability Protocol Cost
open scoped Classical
variable {I J A B V E : Type} [Fintype I] [Fintype J]
  {edge : Graph V} {s t : I → V} {u v : J → V}
  {b ε : I → ℝ} {c δ : J → ℝ}
  {xs : List (Send V A ℝ)} {ys : List (Send V B ℝ)}

theorem realized (l : Realized edge (ids I) s t b ε xs)
    (r : Realized edge (ids J) u v c δ ys) :
    Realized edge (ids (I ⊕ J)) (Sum.elim s u) (Sum.elim t v) (Sum.elim b c)
      (Sum.elim ε δ) (xs.map (rename Sum.inl) ++ ys.map (rename Sum.inr)) := by
  obtain ⟨Ω, fΩ, D, X, f, p, src, dst, nd, prod, sch, dec⟩ := l
  obtain ⟨Ψ, fΨ, L, Y, g, q, src', dst', nd', prod', sch', dec'⟩ := r
  let Z := both X Y
  let P := fun a => a ∈ (ids (I ⊕ J)).map (labels f g) ++ seeds p q
  let W := start P (Sum.elim src src')
  obtain ⟨uniq, ml, mr⟩ := inputs f g p q nd nd'
  have ind : ProductInputs (product D L) Z P := by
    apply independent
    · rw [show (fun a => P (.inl a)) = (fun a => a ∈ (ids I).map f ++ p) from
        funext fun a => propext (ml a)]
      exact prod
    · rw [show (fun a => P (.inr a)) = (fun a => a ∈ (ids J).map g ++ q) from
        funext fun a => propext (mr a)]
      exact prod'
  have obs (a) : Z (.inl a) = (X a).comap Prod.fst := rfl
  have obs' (a) : Z (.inr a) = (Y a).comap Prod.snd := rfl
  have first : Keeps Sum.inl (start (fun a => a ∈ (ids I).map f ++ p) src) W :=
    fun _ a h => ⟨(ml a).mpr h.1, h.2⟩
  have second : Keeps Sum.inr (start (fun a => a ∈ (ids J).map g ++ q) src') W :=
    fun _ a h => ⟨(mr a).mpr h.1, h.2⟩
  obtain ⟨run, done⟩ := lift_schedule obs sch first
  obtain ⟨run', done'⟩ := lift_schedule obs' sch' (second.later (xs.map (rename Sum.inl)))
  refine ⟨Ω × Ψ, inferInstance, product D L, Z, labels f g, seeds p q,
    Sum.elim src src', Sum.elim dst dst', uniq, ind, run.append run', ?_⟩
  rintro (i|j) _
  · obtain ⟨a, z, d⟩ := dec i (by simp)
    refine ⟨a, z, ?_⟩
    rw [finish_append]
    exact lift_decoder (f := Sum.inl) (x := f i) obs (first_expect D L) (done.later _) d
  · obtain ⟨a, z, d⟩ := dec' j (by simp)
    refine ⟨a, z, ?_⟩
    rw [finish_append]
    exact lift_decoder (f := Sum.inr) (x := g j) obs' (second_expect D L) done' d

theorem randomized (l : Randomized edge (ids I) s t b ε xs)
    (r : Randomized edge (ids J) u v c δ ys) :
    Randomized edge (ids (I ⊕ J)) (Sum.elim s u) (Sum.elim t v) (Sum.elim b c)
      (Sum.elim ε δ) (xs.map (rename Sum.inl) ++ ys.map (rename Sum.inr)) := by
  obtain ⟨Ω, fΩ, D, err, branch, avg⟩ := l
  obtain ⟨Ψ, fΨ, L, err', branch', avg'⟩ := r
  refine ⟨Ω × Ψ, inferInstance, product D L, fun z => Sum.elim (err z.1) (err' z.2),
    fun z => realized (branch z.1) (branch' z.2), ?_⟩
  rintro (i|j) _
  · exact (first_expect D L (fun w => err w i)).le.trans (avg i (by simp))
  · exact (second_expect D L (fun w => err' w j)).le.trans (avg' j (by simp))

variable {es : List E} {ends : E → V × V} {a d : E → ℝ}

def relabel (f : A → B) (e : Event E V A) : Event E V B := (e.1, rename f e.2)

theorem block (l : Block (ids I) es ends s t b ε a) (r : Block (ids J) es ends u v c δ d) :
    Block (ids (I ⊕ J)) es ends (Sum.elim s u) (Sum.elim t v) (Sum.elim b c)
      (Sum.elim ε δ) (fun e => a e + d e) := by
  obtain ⟨A, x, legal, run, used⟩ := l
  obtain ⟨B, y, legal', run', used'⟩ := r
  refine ⟨A ⊕ B, x.map (relabel Sum.inl) ++ y.map (relabel Sum.inr), ?_, ?_, ?_⟩
  · intro e he
    rcases List.mem_append.mp he with h | h
    · obtain ⟨f, hf, rfl⟩ := List.mem_map.mp h
      exact legal f hf
    · obtain ⟨f, hf, rfl⟩ := List.mem_map.mp h
      exact legal' f hf
  · have pair := randomized run run'
    simp only [List.map_append, List.map_map] at pair ⊢
    exact pair
  · intro e he
    simp only [load, List.map_append, List.sum_append, List.map_map]
    exact add_le_add (used e he) (used' e he)

open Filter Topology

theorem parallel (l : Achievable (ids I) es ends s t b a)
    (r : Achievable (ids J) es ends u v c d) :
    Achievable (ids (I ⊕ J)) es ends (Sum.elim s u) (Sum.elim t v) (Sum.elim b c)
      (fun e => a e + d e) := by
  obtain ⟨bits, err, load, blocks, rate, zero, budget⟩ := l
  obtain ⟨bits', err', load', blocks', rate', zero', budget'⟩ := r
  refine ⟨fun n => Sum.elim (bits n) (bits' n), fun n => Sum.elim (err n) (err' n),
    fun n e => load n e + load' n e, fun n => block (blocks n) (blocks' n), ?_, ?_, ?_⟩
  · rintro (i|j) _
    · exact rate i (by simp)
    · exact rate' j (by simp)
  · rintro (i|j) _
    · exact zero i (by simp)
    · exact zero' j (by simp)
  · intro e he z hz
    filter_upwards [budget e he (z/2) (half_pos hz), budget' e he (z/2) (half_pos hz)]
      with n hn hn'
    rw [add_div]
    linarith only [hn, hn']

end K33e.Capacity
