import K33e.Information.RecordsOnSet

/-!
# Communication cost from the transcript inequality (Section IV-B)

The zero-error lemma and the vanishing-error converse below both use
the general eight-node records theorem through records_on_set. The latter
keeps the mutual information term until the Fano estimate is applied.
-/
noncomputable section
namespace K33e.Transcript
open Protocol Entropy Probability
open scoped Classical
variable {V A I : Type} {edge : V → V → Prop} {d : V → V → ℝ}
    {es : List (Send V A ℝ)} {nodes : List V} {rows : List (Row V ℝ)} {tax : V → ℝ}

/-- Initial total correlation is zero because distinct source inputs are
independent. All prior events remain in each receiver's view. -/
theorem sequence_of_records {Ω : Type} [Fintype Ω] (D : Law Ω) (X : A → Setoid Ω)
    (all : ∀ v, v ∈ nodes) (src : A → V) (xs : List A)
    (nd : xs.Nodup) (prod : ProductInputs D X (fun a => a ∈ xs))
    (run : Scheduled X edge (start (fun a => a ∈ xs) src) es) :
    SeqBound (D.H X) (start (fun a => a ∈ xs) src) es := by
  letI : Fintype V := ⟨nodes.toFinset, fun v => List.mem_toFinset.mpr (all v)⟩
  have empty : D.H X (blank A) = 0 := by
    have eq : Bridge.signal (view X (blank A)) = Bridge.trivialObs Ω := by
      apply Bridge.ext
      intro a b
      exact ⟨fun _ => rfl, fun _ _ h => False.elim h⟩
    change Bridge.bits D (Bridge.signal (view X (blank A))) = 0
    rw [eq, Bridge.bits_trivial]
  intro C S mem
  rw [initial_sum (D.shannon X) empty prod.independent src C S mem xs nd (fun _ ha => ha),
    sub_self, sub_zero]
  exact records_on_set D X run C S mem

/-- Information form. This is the common finite-block estimate for exact
decoding and for sequences of codes whose error tends to zero. -/
theorem information_cost {Ω : Type} [Fintype Ω] (D : Law Ω) (X : A → Setoid Ω)
    (c : Certificate nodes rows tax edge d) (all : ∀ v, v ∈ nodes)
    (src dst : A → V) (xs : List A) (es : List (Send V A ℝ))
    (nd : xs.Nodup) (prod : ProductInputs D X (fun a => a ∈ xs))
    (run : Scheduled X edge (start (fun a => a ∈ xs) src) es) :
    (xs.map (demand (D.H X) src dst (finish (start (fun a => a ∈ xs) src) es) d)).sum ≤
      (es.map (charge d)).sum :=
  finite_block_of_sequence (D.shannon X) c all src dst xs es nd prod.independent (run.causal D)
    (sequence_of_records D X all src xs nd prod run)

/-- The manuscript's zero-error cost inequality. The weights are given by
a list of pairs (weight, vertex set). The feasible-set conditions are
diameter domination and equality for each non-loop physical edge. -/
theorem communication_cost {Ω : Type} [Fintype Ω] (D : Law Ω) (X : A → Setoid Ω)
    (nodes : List V) (unique : nodes.Nodup) (all : ∀ v, v ∈ nodes)
    {k : ℝ} {r : Protection.Rows ℝ V} (m : Protection.Metric d)
    (weights : ∀ h ∈ r, 0 ≤ h.1)
    (diam : ∀ t : List V, t.Nodup → ∀ x ∈ t, ∀ y ∈ t, d x y ≤ Protection.value k r t)
    (tight : ∀ u v, edge u v → u ≠ v → Protection.Tight d k r u v)
    (src dst : A → V) (xs : List A) (es : List (Send V A ℝ))
    (nd : xs.Nodup) (prod : ProductInputs D X (fun a => a ∈ xs))
    (run : Scheduled X edge (start (fun a => a ∈ xs) src) es)
    (dec : ∀ x ∈ xs, Knows X (finish (start (fun a => a ∈ xs) src) es) (dst x) x) :
    (xs.map (fun x => d (src x) (dst x) * D.entropy (X x))).sum ≤
      (es.map (charge d)).sum := by
  have c := Entropy.from_diameter nodes unique all m weights diam tight
  refine le_trans ?_ (information_cost D X c all src dst xs es nd prod run)
  apply List.sum_le_sum
  intro x hx
  have eq (S : A → Prop) : Protocol.join (blank A) S = S := by
    funext a
    simp [Protocol.join, blank]
  have given := inc_of_functional D X x _ (dec x hx)
  simp only [demand, info, eq, inc_blank, given, sub_zero, le_refl]

variable {sessions : List I} {src dst : I → V} {bits err : I → ℝ}

/-- The finite-block estimate with arbitrary private seeds and per-session
decoding error. No entropy inequality is assumed of the block. -/
theorem block_cost (b : Certificate nodes rows tax edge d) (all : ∀ v, v ∈ nodes)
    (block : Realized edge sessions src dst bits err es) :
    (sessions.map (fun i => d (src i) (dst i) * ((1 - err i) * bits i - 1))).sum ≤
      (es.map (charge d)).sum := by
  obtain ⟨Ω, fΩ, D, X, label, seeds, source, sink, nd, prod, run, dec⟩ := block
  let xs := sessions.map label ++ seeds
  let initial := start (fun a => a ∈ xs) source
  let terminal := finish initial es
  let pay := demand (D.H X) source sink terminal d
  have upper := information_cost D X b all source sink xs es nd prod run
  change (xs.map pay).sum ≤ _ at upper
  unfold xs at upper
  rw [List.map_append, List.sum_append, List.map_map] at upper
  have privateSeed : 0 ≤ (seeds.map pay).sum := by
    apply List.sum_nonneg
    intro y hy
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hy
    exact mul_nonneg (b.nonneg _ _) ((D.shannon X).info_nonneg _ _ _)
  refine le_trans ?_ ((le_add_of_nonneg_right privateSeed).trans upper)
  apply List.sum_le_sum
  intro i hi
  obtain ⟨hs, ht, decoded⟩ := dec i hi
  change _ ≤ d (source (label i)) (sink (label i)) *
      info (D.H X) (label i) (blank A) (terminal (sink (label i)))
  rw [hs, ht]
  exact mul_le_mul_of_nonneg_left decoded.lower (b.nonneg _ _)

private theorem expect_map_sum {C : Type} [Fintype C] (D : Law C)
    (xs : List I) (F : C → I → ℝ) :
    D.expect (fun c => (xs.map (F c)).sum) =
      (xs.map (fun i => D.expect (fun c => F c i))).sum := by
  induction xs with
  | nil => simp only [List.map_nil, List.sum_nil, D.expect_const]
  | cons i xs ih => simp only [List.map_cons, List.sum_cons, D.expect_add, ih]

/-- The finite cost bound with public and private random seeds. -/
theorem randomized_block_cost (b : Certificate nodes rows tax edge d) (all : ∀ v, v ∈ nodes)
    (block : Randomized edge sessions src dst bits err es) :
    (sessions.map (fun i => d (src i) (dst i) * ((1 - err i) * bits i - 1))).sum ≤
      (es.map (charge d)).sum := by
  have nonneg := block.nonneg
  obtain ⟨C, fC, D, e, branches, avg⟩ := block
  let F (c : C) (i : I) := d (src i) (dst i) * ((1 - e c i) * bits i - 1)
  have upper : D.expect (fun c => (sessions.map (F c)).sum) ≤ (es.map (charge d)).sum :=
    D.expect_le fun c => Transcript.block_cost b all (branches c)
  rw [expect_map_sum] at upper
  refine le_trans ?_ upper
  apply List.sum_le_sum
  intro i hi
  have hfactor (c : C) : F c i = ((1 - e c i) * bits i - 1) * d (src i) (dst i) :=
    mul_comm _ _
  simp only [hfactor, D.expect_mul, D.expect_sub, D.expect_const]
  rw [mul_comm (d _ _)]
  apply mul_le_mul_of_nonneg_right _ (b.nonneg _ _)
  linarith only [mul_le_mul_of_nonneg_right (avg i hi) (nonneg i hi).1]

/-- The graph argument supplies these weights for every length function. -/
theorem priceBound (c : Certificate nodes rows tax edge d)
    (all : ∀ v, v ∈ nodes) : PriceBound edge d :=
  fun run => Transcript.randomized_block_cost c all run

end K33e.Transcript
