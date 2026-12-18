import Foundations.Metric

/-! The unit-price graph Γ₃,₃. The labels of aᵢ, bⱼ, o and xᵢⱼ are
i, 3+j, 6 and 7+3i+j respectively, for 0 ≤ i,j < 3. -/
namespace PaperTools.Net.Gamma

/-- Each row stores the 16 entries in nibbles from right to left.
The (u,v)-entry is the v-th digit of the u-th row, counting from zero. -/
def distances : Array Nat :=
  #[0x3333331112222440, 0x3331113332222404,
    0x1113333332222044, 0x3313313312440222,
    0x3133133132404222, 0x1331331332044222,
    0x1111111110222222, 0x2222222201331331,
    0x2222222021313331, 0x2222220221133331,
    0x2222202221331313, 0x2222022221313313,
    0x2220222221133313, 0x2202222221331133,
    0x2022222221313133, 0x0222222221133133]

def metric : NCC41.Metric where
  n := 16
  dist u v := ((distances.getD u 0) >>> (4 * v)) % 16
  edges :=
    #[(0,7),(0,8),(0,9),(1,10),(1,11),(1,12),
     (2,13),(2,14),(2,15),(3,7),(3,10),(3,13),
     (4,8),(4,11),(4,14),(5,9),(5,12),(5,15),
     (6,7),(6,8),(6,9),(6,10),(6,11),(6,12),
     (6,13),(6,14),(6,15)]
  demands :=
    #[(0,1),(0,2),(1,2),(3,4),(3,5),(4,5)]

theorem size : metric.n = 16 := rfl

open NCC41 NCC41.Metric

private def edgeTest (n : Nat) (d : Nat → Nat → Nat) (p : Nat × Nat) : Bool :=
  (List.range n).all fun w =>
    w == p.1 || w == p.2 || decide (d p.1 p.2 < d p.1 w + d w p.2)

private def demandTest (n : Nat) (d : Nat → Nat → Nat) (p : Nat × Nat) : Bool :=
  decide (0 < d p.1 p.2) && (List.range n).all fun w =>
    w == p.1 || w == p.2 ||
    (decide (d p.1 w < d p.1 p.2 + d p.2 w) &&
     decide (d p.2 w < d p.1 p.2 + d p.1 w))

private def lawTest (m : Metric) : Bool :=
  (List.range m.n).all fun u => m.dist u u == 0 &&
    (List.range m.n).all fun v => m.dist u v == m.dist v u &&
      (List.range m.n).all fun w => decide (m.dist u v ≤ m.dist u w + m.dist w v)

private theorem except_ends {P : Prop} {x u v : Nat} :
    ((x = u ∨ x = v) ∨ P) ↔ (x ≠ u → x ≠ v → P) := by
  grind

private theorem build_valid {n : Nat} {d : Nat → Nat → Nat}
    (e : Array (Nat × Nat)) (r : Array (Nat × Nat))
    (he : e = ((pairs n).filter (edgeTest n d)).toArray)
    (hr : r = ((pairs n).filter (demandTest n d)).toArray)
    (h : lawTest ⟨n, d, e, r⟩ = true) : Valid ⟨n, d, e, r⟩ := by
  simp only [lawTest, List.all_eq_true, List.mem_range, Bool.and_eq_true,
    beq_iff_eq, decide_eq_true_eq] at h
  refine ⟨fun u hu => (h u hu).1, fun u hu v hv => ((h u hu).2 v hv).1,
    fun u hu v hv => ((h u hu).2 v hv).2, ?_, ?_, ?_, ?_⟩
  · intro u v
    simp only [he, List.mem_toArray, List.mem_filter, mem_pairs, edgeTest,
      List.all_eq_true, List.mem_range, Bool.or_eq_true_iff, beq_iff_eq, decide_eq_true_eq,
      except_ends, and_assoc]
  · intro u v
    simp only [hr, List.mem_toArray, List.mem_filter, mem_pairs, demandTest,
      List.all_eq_true, List.mem_range, Bool.or_eq_true_iff, Bool.and_eq_true, beq_iff_eq,
      decide_eq_true_eq, except_ends, and_assoc]
  · simp only [he, List.toList_toArray]
    exact List.filter_sublist.nodup (pairs_nodup n)
  · simp only [hr, List.toList_toArray]
    exact List.filter_sublist.nodup (pairs_nodup n)

set_option maxRecDepth 10000
set_option maxHeartbeats 8000000
theorem valid : metric.Valid := by
  exact build_valid (n := 16) (d := metric.dist) metric.edges metric.demands rfl rfl rfl

theorem positive : metric.Positive := by
  have h : metric.route = "entropy" := by rfl
  exact valid.positive ((NCC41.Metric.route_entropy _).mp h).1

theorem edge_one {u v : Nat} (h : NCC41.Metric.Link metric.edges u v) :
    metric.dist u v = 1 := by
  have h₀ : metric.edges.toList.all (fun e => metric.dist e.1 e.2 == 1) = true := by rfl
  rcases h with h | h
  · exact beq_iff_eq.mp (List.all_eq_true.mp h₀ (u,v) (Array.mem_toList_iff.mpr h))
  · obtain ⟨lt,hu,_⟩ := (valid.edges_iff v u).mp h
    rw [valid.symm u hu v (Nat.lt_trans lt hu)]
    exact beq_iff_eq.mp (List.all_eq_true.mp h₀ (v,u) (Array.mem_toList_iff.mpr h))

theorem demand_four {u v : Nat} (h : NCC41.Metric.Link metric.demands u v) :
    metric.dist u v = 4 := by
  have h₀ : metric.demands.toList.all (fun e => metric.dist e.1 e.2 == 4) = true := by rfl
  rcases h with h | h
  · exact beq_iff_eq.mp (List.all_eq_true.mp h₀ (u,v) (Array.mem_toList_iff.mpr h))
  · obtain ⟨lt,hu,_⟩ := (valid.demands_iff v u).mp h
    rw [valid.symm u hu v (Nat.lt_trans lt hu)]
    exact beq_iff_eq.mp (List.all_eq_true.mp h₀ (v,u) (Array.mem_toList_iff.mpr h))

/-- Every distance is attained by a walk and lower-bounds the length of any
walk with the same endpoints. Each step has length one by `edge_one`. -/
theorem shortest {u v : Nat} (hu : u < 16) (hv : v < 16) :
    metric.Walk u v (metric.dist u v) ∧
    ∀ t, metric.Walk u v t → metric.dist u v ≤ t :=
  ⟨valid.realizes positive u v hu hv, fun _ w => (w.lower valid).2.2⟩

end PaperTools.Net.Gamma
