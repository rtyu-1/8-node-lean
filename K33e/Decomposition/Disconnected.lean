import K33e.Decomposition.Component

/-!
# Cost comparison without a connectivity assumption

A cut separating components has zero price on every physical edge, so
its asymptotic price inequality forces every session across it to have
rate zero. Within components, the sum of the projected metrics bounds the
reward of every session that has a path. This rules out a Farkas separator
without requiring a shortest path between disconnected endpoints.
-/

noncomputable section

namespace K33e.Cost

open Protocol LP Component
open scoped Classical

variable {E V I : Type} {edges : List E} {ends : E → V × V} {G : Graph V}
  {price : E → ℝ} {sessions : List I} {src dst : I → V} {rate : I → ℝ} {cap : E → ℝ}

/-- Price an arbitrary symmetric distance dominated by the physical prices. -/
theorem compare_price (run : Achievable sessions edges ends src dst rate cap)
    (nd : edges.Nodup) (hp : nonneg edges price) {d : V → V → ℝ}
    (b : PriceBound (edgeGraph edges ends) d) (sym : ∀ x y, d x y = d y x)
    (bounded : ∀ e ∈ edges, d (ends e).1 (ends e).2 ≤ price e) :
    bill sessions (fun i => d (src i) (dst i)) rate ≤ bill edges price cap := by
  apply asymptotic run hp
  rintro bits err used ⟨A,es,legal,protocol,within⟩
  rw [bill_eq]
  refine (b protocol).trans (le_trans ?_ (bill_le edges price _ _ hp within))
  rw [List.map_map, bill_load nd price es (fun m hm => (legal m hm).1)]
  apply List.sum_le_sum
  intro m hm
  obtain ⟨he,hop,pos⟩ := legal m hm
  apply mul_le_mul_of_nonneg_right _ pos
  have h := bounded m.1 he
  rcases hop with hpair | hpair
  · rw [hpair] at h; exact h
  · rw [hpair] at h; exact (sym _ _).le.trans h

namespace Component

theorem one_le_sum {J : Type} {f : J → ℝ} {js : List J}
    (pos : ∀ j ∈ js, 0 ≤ f j) {j : J} (hj : j ∈ js) : f j ≤ (js.map f).sum := by
  induction js with
  | nil => contradiction
  | cons k ks ih =>
    rw [List.map_cons, List.sum_cons]
    have ht : ∀ j ∈ ks, 0 ≤ f j := fun i hi => pos i (List.mem_cons_of_mem _ hi)
    rcases List.mem_cons.mp hj with rfl | h
    · apply le_add_of_nonneg_right
      apply List.sum_nonneg
      rintro _ hi
      obtain ⟨i, hit, rfl⟩ := List.mem_map.mp hi
      exact ht i hit
    · exact (ih ht h).trans (le_add_of_nonneg_left (pos _ List.mem_cons_self))

private def two : Graph Bool := fun x y => x ≠ y
private def unitDist (x y : Bool) : ℝ := if x = y then 0 else 1

private theorem free_two : JFree two := by
  rintro ⟨B,model⟩
  obtain ⟨x,hx⟩ := model.inhabited (.mid true)
  obtain ⟨y,hy⟩ := model.inhabited (.mid false)
  obtain ⟨z,hz⟩ := model.inhabited (.pole true true)
  have xy : x ≠ y := fun h => by subst y; cases model.separate hx hy
  have xz : x ≠ z := fun h => by subst z; cases model.separate hx hz
  have yz : y ≠ z := fun h => by subst z; cases model.separate hy hz
  cases x <;> cases y <;> cases z <;> simp_all

private theorem unit_metric : Protection.Metric unitDist := by
  constructor
  · intro x y; unfold unitDist; split <;> simp
  · intro x; simp [unitDist]
  · intro x y; simp [unitDist, eq_comm]
  · intro x y z; cases x <;> cases y <;> cases z <;> norm_num [unitDist]

private theorem unit_geo : Intrinsic unitDist two := by
  intro x y
  by_cases eq : x = y
  · subst y; exact .stay _
  exact .step eq (.stay y) (by rw [unit_metric.diag, add_zero])

private theorem two_bound (blocks : CutVertex.Blocks) : PriceBound two unitDist := by
  have linked (P : Bool → Prop) : Linked two P := by
    intro x y hx hy
    by_cases eq : x = y
    · subst y; exact .stay hx
    exact .hop hx hy eq
  intro I A sessions src dst bits err es run
  exact blocks ⟨[true,false],by intro x; cases x <;> simp⟩ (fun _ _ h => Ne.symm h)
    (fun _ h => h rfl) free_two ⟨linked _,fun _ => linked _⟩ unit_metric unit_geo run

/-- A physical edge never crosses a union of components. -/
theorem zero_cross (blocks : CutVertex.Blocks)
    (run : Achievable sessions edges ends src dst rate cap)
    (nd : edges.Nodup) {i : I} (hi : i ∈ sessions)
    (out : ¬ reach (edgeGraph edges ends) (src i) (dst i)) : rate i = 0 := by
  let flag (x : V) := decide (reach (edgeGraph edges ends) (src i) x)
  let d (x y : V) := unitDist (flag x) (flag y)
  have b : PriceBound (edgeGraph edges ends) d :=
    PriceBound.pullIntrinsic (two_bound blocks) unit_metric unit_geo flag
  have low : ∀ j ∈ sessions, 0 ≤ d (src j) (dst j) * rate j :=
    fun j hj => mul_nonneg (unit_metric.nonneg _ _) (run.rates j hj)
  have sep : d (src i) (dst i) = 1 := by
    simp [d, unitDist, flag, out, reach_refl]
  have upper := compare_price run nd (price := fun _ => 0) (fun _ _ => le_rfl)
    (d := d) b (fun x y => unit_metric.sym _ _) (by
      intro e he
      have same : flag (ends e).1 = flag (ends e).2 := by
        unfold flag
        rw [show reach (edgeGraph edges ends) (src i) (ends e).1 =
          reach (edgeGraph edges ends) (src i) (ends e).2 from propext (edge_iff he)]
      simp [d, same, unit_metric.diag])
  rw [bill_eq, bill_eq] at upper
  simp only [zero_mul, List.sum_map_zero] at upper
  have one := (one_le_sum (f := fun j => d (src j) (dst j) * rate j) low hi).trans upper
  rw [sep, one_mul] at one
  exact le_antisymm one (run.rates i hi)

def combined (edges : List E) (ends : E → V × V) (price : E → ℝ) (ks : List V)
    (x y : V) : ℝ := (ks.map fun k => distance edges ends price k x y).sum

theorem combined_bound (blocks : CutVertex.Blocks) (enum : Enumerated V)
    (free : JFree (edgeGraph edges ends)) (nd : edges.Nodup)
    (hp : nonneg edges price) (ks : List V) :
    PriceBound (edgeGraph edges ends) (combined edges ends price ks) := by
  induction ks with
  | nil =>
    intro I A sessions src dst bits err es run
    unfold charge
    simp [combined]
  | cons k ks ih =>
    have eq : combined edges ends price (k :: ks) =
        fun x y => distance edges ends price k x y + combined edges ends price ks x y := by
      funext x y
      simp [combined]
    rw [eq]
    intro I A sessions src dst bits err es run
    exact PriceBound.add (d := distance edges ends price k)
      (d' := combined edges ends price ks) (local_bound blocks enum free nd hp k) ih run

theorem combined_sym (hp : nonneg edges price) (ks : List V) (x y : V) :
    combined edges ends price ks x y = combined edges ends price ks y x := by
  unfold combined
  apply congrArg List.sum
  apply List.map_congr_left
  intro k _
  exact dist_symm (connected edges ends k) hp _ _

theorem local_zero {k : V} (fixed : rep (edgeGraph edges ends) k = k)
    (hp : nonneg edges price) {e : E} (he : e ∈ edges)
    (miss : rep (edgeGraph edges ends) (ends e).1 ≠ k) :
    distance edges ends price k (ends e).1 (ends e).2 = 0 := by
  have out : ¬ reach (edgeGraph edges ends) k (ends e).1 :=
    fun h => miss ((same_rep (edgeGraph_symm edges ends) h).symm.trans fixed)
  have out' := mt (edge_iff (ends := ends) he).mpr out
  have eq : project (edgeGraph edges ends) k (ends e).1 =
      project (edgeGraph edges ends) k (ends e).2 :=
    Subtype.ext ((collapse out).trans (collapse out').symm)
  rw [distance, eq, dist_self _ hp]

/-- A physical edge has both endpoints in the same component. Each
representative occurs once, so the edge price is charged at most once. -/
theorem combined_edge (nd : edges.Nodup) (hp : nonneg edges price)
    (ks : List V) (unique : ks.Nodup) (fixed : ∀ k ∈ ks, rep (edgeGraph edges ends) k = k)
    {e : E} (he : e ∈ edges) :
    combined edges ends price ks (ends e).1 (ends e).2 ≤
      if rep (edgeGraph edges ends) (ends e).1 ∈ ks then price e else 0 := by
  induction ks with
  | nil => simp [combined]
  | cons k ks ih =>
    obtain ⟨out,nd'⟩ := List.nodup_cons.mp unique
    have tail := ih nd' (fun a ha => fixed a (List.mem_cons_of_mem _ ha))
    rw [combined, List.map_cons, List.sum_cons]
    by_cases eq : rep (edgeGraph edges ends) (ends e).1 = k
    · rw [eq, if_neg out] at tail
      rw [if_pos (List.mem_cons.mpr (.inl eq))]
      have head : distance edges ends price k (ends e).1 (ends e).2 ≤ price e :=
        dist_edge_le (mapped edges ends k) nd hp he
      exact (add_le_add head tail).trans_eq (add_zero _)
    · rw [local_zero (fixed k List.mem_cons_self) hp he eq, zero_add]
      simpa only [List.mem_cons, eq, false_or] using tail

theorem compare_reward (blocks : CutVertex.Blocks)
    (run : Achievable sessions edges ends src dst rate cap)
    (nd : edges.Nodup) (hp : nonneg edges price)
    {reward : I → ℝ} (valid : ∀ i ∈ sessions, ∀ p ∈ routes edges ends (src i) (dst i),
      reward i ≤ bill edges price (incidence usesEdge p))
    (ks : List V) (covers : ∀ x, rep (edgeGraph edges ends) x ∈ ks) :
    bill sessions rate reward ≤
      bill sessions (fun i => combined edges ends price ks (src i) (dst i)) rate := by
  rw [bill_eq, bill_eq]
  apply List.sum_le_sum
  intro i hi
  by_cases link : reach (edgeGraph edges ends) (src i) (dst i)
  · let k := rep (edgeGraph edges ends) (src i)
    have hx : reach (edgeGraph edges ends) k (src i) :=
      (reaches_rep _ _).reverse (edgeGraph_symm edges ends)
    obtain ⟨p, h, eq⟩ := local_path k price hx (hx.join link)
    have low := (valid i hi p h).trans_eq eq
    have upper : distance edges ends price k (src i) (dst i) ≤
        combined edges ends price ks (src i) (dst i) :=
      one_le_sum (f := fun z => distance edges ends price z (src i) (dst i))
        (fun _ _ => dist_nonneg _ hp _ _) (covers _)
    rw [mul_comm (rate i)]
    exact mul_le_mul_of_nonneg_right (low.trans upper) (run.rates i hi)
  · simp [zero_cross blocks run nd hi link]

end Component

/-- Equivalence on all finite graphs, conditional only on the price
theorem for loopless, two-connected, J-free blocks with intrinsic metrics.
Session identifiers and physical edge identifiers are enumerated once. -/
theorem general_iff (blocks : CutVertex.Blocks) (enum : Enumerated V)
    (free : JFree (edgeGraph edges ends)) (nd : edges.Nodup) (unique : sessions.Nodup) :
    Achievable sessions edges ends src dst rate cap ↔
    path_feasible sessions edges (fun i => routes edges ends (src i) (dst i))
      usesEdge rate cap := by
  refine ⟨fun run => ?_, Routing.achievable unique⟩
  rcases path_farkas sessions edges (fun i => routes edges ends (src i) (dst i))
    usesEdge rate cap with ok | ⟨price,reward,hp,valid,gap⟩
  · exact ok
  let G := edgeGraph edges ends
  obtain ⟨nodes,all⟩ := enum
  let ks := (nodes.map (rep G)).dedup
  have covers : ∀ x, rep G x ∈ ks := fun x => List.mem_dedup.mpr (List.mem_map_of_mem (all x))
  have fixed : ∀ k ∈ ks, rep G k = k := by
    intro k hk
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp hk)
    exact (same_rep (edgeGraph_symm edges ends) (reaches_rep G x)).symm
  have low := compare_reward blocks run nd hp valid ks covers
  have high := compare_price run nd hp (d := combined edges ends price ks)
    (combined_bound blocks ⟨nodes,all⟩ free nd hp ks) (combined_sym hp ks) (by
      intro e he
      have price_bound := combined_edge nd hp ks (List.nodup_dedup _) fixed he
      rw [if_pos (covers (ends e).1)] at price_bound
      exact price_bound)
  exact False.elim (not_lt_of_ge (low.trans high) gap)

end K33e.Cost
