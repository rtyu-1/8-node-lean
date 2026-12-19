import K33e.Decomposition.Disconnected

/-!
# Strict metric certificates of nonroutability

A path LP separator can be tightened to a pseudometric even on a
disconnected network. Each component contributes its own shortest-path
metric. The extra distance between components can be chosen to dominate
every positive session reward without changing any physical edge price.
This argument uses neither a forbidden-minor assumption nor a coding
converse.
-/

noncomputable section
namespace K33e.Lift

open LP Cost Cost.Component Filter
open scoped Classical

variable {I E V : Type} {sessions : List I} {es : List E} {ends : E → V × V}
  {src dst : I → V} {rate : I → ℝ} {cap : E → ℝ} {price : E → ℝ}

theorem cap_nonneg (run : Cost.Achievable sessions es ends src dst rate cap) :
    LP.nonneg es cap := by
  obtain ⟨bits,err,used,blocks,_,_,budget⟩ := run
  intro e he
  apply ge_of_tendsto (padded_limit (budget e he))
  apply Eventually.of_forall
  intro n
  obtain ⟨A,events,legal,_,within⟩ := blocks n
  refine le_trans (div_nonneg (le_trans ?_ (within e he)) (Nat.cast_nonneg _)) (le_max_left _ _)
  unfold load
  apply List.sum_nonneg
  intro b hb
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hb
  split
  · exact (legal m hm).2.2
  · exact le_rfl

private theorem metric_add {d f : V → V → ℝ} (m : Protection.Metric d)
    (n : Protection.Metric f) : Protection.Metric (fun x y => d x y + f x y) := by
  refine ⟨fun x y => add_nonneg (m.nonneg x y) (n.nonneg x y), ?_, ?_, ?_⟩
  · intro x
    rw [m.diag, n.diag, add_zero]
  · intro x y
    rw [m.sym x y, n.sym x y]
  · intro x y z
    linarith only [m.tri x y z, n.tri x y z]

private theorem combined_metric (ends : E → V × V) (hp : nonneg es price) (ks : List V) :
    Protection.Metric (combined es ends price ks) := by
  induction ks with
  | nil =>
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intros <;> simp [combined]
  | cons k ks ih =>
    let m := Cost.metric (connected es ends k) hp
    let π := project (edgeGraph es ends) k
    have localMetric : Protection.Metric (distance es ends price k) :=
      ⟨fun x y => m.nonneg (π x) (π y), fun x => m.diag (π x),
       fun x y => m.sym (π x) (π y), fun x y z => m.tri (π x) (π y) (π z)⟩
    simpa only [combined, List.map_cons, List.sum_cons] using metric_add localMetric ih

private theorem cross_metric (G : Graph V) {b : ℝ} (pos : 0 ≤ b) :
    Protection.Metric (fun x y => if rep G x = rep G y then 0 else b) := by
  constructor
  · intro x y
    split <;> first | exact le_rfl | exact pos
  · intro x
    simp
  · intro x y
    simp [eq_comm]
  · intro x y z
    by_cases a : rep G x = rep G z
    · simp [a]
    by_cases c : rep G z = rep G y
    · simp [← c]
    rw [if_neg a, if_neg c]
    split
    · exact add_nonneg pos pos
    · exact le_add_of_nonneg_right pos

/-- Every nonnegative demand vector outside the fractional routing region
admits a strict distance certificate on the original vertex set. -/
theorem metric_gap_of_nonneg (enum : Enumerated V) (nd : es.Nodup)
    (rates : LP.nonneg sessions rate) (caps : LP.nonneg es cap)
    (bad : ¬ LP.path_feasible sessions es (fun i => LP.routes es ends (src i) (dst i))
      LP.usesEdge rate cap) :
    ∃ d : V → V → ℝ, Protection.Metric d ∧
      bill es (fun e => d (ends e).1 (ends e).2) cap <
        bill sessions (fun i => d (src i) (dst i)) rate := by
  rcases path_farkas sessions es (fun i => routes es ends (src i) (dst i))
      usesEdge rate cap with ok | ⟨p,r,hp,valid,gap⟩
  · exact (bad ok).elim
  let G := edgeGraph es ends
  have sym : Undirected G := edgeGraph_symm es ends
  obtain ⟨nodes,all⟩ := enum
  let ks := (nodes.map (rep G)).dedup
  have covers : ∀ x, rep G x ∈ ks := fun x =>
    List.mem_dedup.mpr (List.mem_map_of_mem (all x))
  have fixed : ∀ k ∈ ks, rep G k = k := by
    intro k hk
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp hk)
    exact (same_rep sym (reaches_rep G x)).symm
  let b := (sessions.map fun i => max (r i) 0).sum
  have bpos : 0 ≤ b := by
    apply List.sum_nonneg
    intro t ht
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp ht
    exact le_max_right _ _
  let d := fun x y => combined es ends p ks x y + if rep G x = rep G y then 0 else b
  have base := combined_metric ends hp ks
  refine ⟨d, metric_add base (cross_metric G bpos), ?_⟩
  have bound : ∀ e ∈ es, d (ends e).1 (ends e).2 ≤ p e := by
    intro e he
    have h := combined_edge (ends := ends) nd hp ks (List.nodup_dedup _) fixed he
    rw [if_pos (covers (ends e).1)] at h
    have same : rep G (ends e).1 = rep G (ends e).2 :=
      same_rep sym (.hop trivial trivial ⟨e,he,.inl rfl⟩)
    simpa only [d, if_pos same, add_zero] using h
  have low : bill es (fun e => d (ends e).1 (ends e).2) cap ≤ bill es p cap := by
    rw [bill_comm es _ cap, bill_comm es p cap]
    exact bill_mono es cap _ _ caps bound
  refine lt_of_le_of_lt low (lt_of_lt_of_le gap (reward_bound _ _ _ _ rates ?_))
  intro i hi
  unfold d
  split
  · next h =>
    have link := same_component sym h
    let k := rep G (src i)
    have hx : reach G k (src i) := (reaches_rep G _).reverse sym
    obtain ⟨path,mem,eq⟩ := local_path k p hx (hx.join link)
    rw [add_zero]
    exact ((valid i hi path mem).trans_eq eq).trans
      (one_le_sum (f := fun j => distance es ends p j (src i) (dst i))
        (fun _ _ => dist_nonneg _ hp _ _) (covers _))
  · have hb : max (r i) 0 ≤ b := one_le_sum (f := fun j => max (r j) 0)
      (fun _ _ => le_max_right _ _) hi
    exact ((le_max_left _ _).trans hb).trans (le_add_of_nonneg_left (base.nonneg _ _))

/-- Specialization to a coding advantage at the stated capacities. -/
theorem metric_gap (enum : Enumerated V) (nd : es.Nodup)
    (run : Cost.Achievable sessions es ends src dst rate cap)
    (bad : ¬ LP.path_feasible sessions es (fun i => LP.routes es ends (src i) (dst i))
      LP.usesEdge rate cap) :
    ∃ d : V → V → ℝ, Protection.Metric d ∧
      bill es (fun e => d (ends e).1 (ends e).2) cap <
        bill sessions (fun i => d (src i) (dst i)) rate :=
  metric_gap_of_nonneg enum nd run.rates (cap_nonneg run) bad

private theorem path_distance {d : V → V → ℝ} (nd : es.Nodup) (m : Protection.Metric d)
    {x y : V} {p : List E} (h : Simple es ends x y p) :
    d x y ≤ cost es (fun e => d (ends e).1 (ends e).2) p := by
  induction h with
  | stay => rw [m.diag, cost_nil]
  | @step x y z e p he hop _ _ fresh ih =>
    have out : e ∉ p := fun h => fresh _ h hop.touches_start
    rw [cost_cons _ _ out, cost_single nd he]
    refine (m.tri x z y).trans (add_le_add ?_ ih)
    rcases hop with a | a
    · rw [a]
    · rw [a]
      exact (m.sym x y).le

/-- Weak duality applied directly to distances, allowing zero-length edges. -/
theorem no_routes {d : V → V → ℝ} (nd : es.Nodup) (m : Protection.Metric d)
    (gap : LP.bill es (fun e => d (ends e).1 (ends e).2) cap <
      LP.bill sessions (fun i => d (src i) (dst i)) rate) :
    ¬ LP.path_feasible sessions es (fun i => LP.routes es ends (src i) (dst i))
      LP.usesEdge rate cap := by
  intro routed
  exact (not_lt_of_ge (path_weak_duality sessions es _ usesEdge rate cap routed
    (fun e => d (ends e).1 (ends e).2) (fun i => d (src i) (dst i))
    (fun _ _ => m.nonneg _ _) (fun _ _ _ h => path_distance nd m (mem_routes.mp h)))) gap

end K33e.Lift
