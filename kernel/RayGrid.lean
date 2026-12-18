import RayCatalog

/-! Check an eight-site metric using the 64 entries of a byte table.
Both lists of pairs, all metric laws and the original upper triangle
are checked. Only strict positivity, not extremality, is needed here. -/
namespace PaperTools.Net.Ray.Grid
open NCC41

def dist (tab u v : Nat) : Nat :=
  Nat.land (Nat.shiftRight tab (Nat.add (Nat.mul 64 u) (Nat.mul 8 v))) 255

def sites := [0,1,2,3,4,5,6,7]
theorem sites_range : sites = List.range 8 := by decide

def grid (tab : Nat) (edges demands : List (Nat × Nat)) : Metric :=
  ⟨8,dist tab,edges.toArray,demands.toArray⟩

def strict (tab : Nat) (uv : Nat × Nat) : Bool :=
  sites.all fun w => Nat.beq w uv.1 || Nat.beq w uv.2 ||
    Nat.blt (dist tab uv.1 uv.2) (Nat.add (dist tab uv.1 w) (dist tab w uv.2))

def terminal (tab : Nat) (uv : Nat × Nat) : Bool :=
  Nat.blt 0 (dist tab uv.1 uv.2) &&
  sites.all fun w => Nat.beq w uv.1 || Nat.beq w uv.2 ||
    (Nat.blt (dist tab uv.1 w) (Nat.add (dist tab uv.1 uv.2) (dist tab uv.2 w)) &&
     Nat.blt (dist tab uv.2 w) (Nat.add (dist tab uv.1 uv.2) (dist tab uv.1 w)))

def ok (tab : Nat) (edges demands : List (Nat × Nat)) (ds : List Nat) :=
  ((grid tab edges demands).values == ds) &&
  (edges == (Metric.pairs 8).filter (strict tab)) &&
  (demands == (Metric.pairs 8).filter (terminal tab)) &&
  sites.all fun i => Nat.beq (dist tab i i) 0 &&
    sites.all fun j => Nat.beq (dist tab i j) (dist tab j i) &&
      (Nat.beq i j || Nat.blt 0 (dist tab i j)) &&
      sites.all fun k => Nat.ble (dist tab i j) (Nat.add (dist tab i k) (dist tab k j))

private theorem neq_or {P : Prop} {i j k : Nat} :
    ((k = i ∨ k = j) ∨ P) ↔ (k ≠ i → k ≠ j → P) := by tauto

theorem valid {tab : Nat} {edges demands : List (Nat × Nat)} {ds : List Nat}
    (h : ok tab edges demands ds = true) :
    (grid tab edges demands).values = ds ∧ (grid tab edges demands).Valid ∧
      (grid tab edges demands).Positive := by
  simp only [ok,sites_range,Bool.and_eq_true_iff,beq_iff_eq,List.all_eq_true,List.mem_range,
    Nat.ble_eq,Nat.beq_eq,Nat.blt_eq,Bool.or_eq_true_iff] at h
  rcases h with ⟨⟨⟨hds,hE⟩,hD⟩,law⟩
  refine ⟨hds,⟨fun i hi => (law i hi).1,fun i hi j hj => ((law i hi).2 j hj).1.1,
    fun i hi j hj => ((law i hi).2 j hj).2,?_,?_,?_,?_⟩,?_⟩
  · intro i j
    simp only [grid,hE,List.mem_toArray,List.mem_filter,Metric.mem_pairs,strict,sites_range,
      List.all_eq_true,List.mem_range,Bool.or_eq_true_iff,Nat.beq_eq,Nat.blt_eq,
      Nat.add_eq,neq_or,and_assoc]
  · intro i j
    simp only [grid,hD,List.mem_toArray,List.mem_filter,Metric.mem_pairs,terminal,sites_range,
      List.all_eq_true,List.mem_range,Bool.or_eq_true_iff,Bool.and_eq_true_iff,Nat.beq_eq,
      Nat.blt_eq,Nat.add_eq,neq_or,and_assoc]
  · simp only [grid,hE,List.toList_toArray]
    exact List.filter_sublist.nodup (Metric.pairs_nodup 8)
  · simp only [grid,hD,List.toList_toArray]
    exact List.filter_sublist.nodup (Metric.pairs_nodup 8)
  · intro i hi j hj ne
    exact ((law i hi).2 j hj).1.2.resolve_left ne

theorem done {tab : Nat} {edges demands : List (Nat × Nat)} {ds : List Nat}
    (h : ok tab edges demands ds = true) (norm : NormalBound (grid tab edges demands)) :
    Done 8 [grid tab edges demands] :=
  Done.singleton rfl (fun _ => norm.price (valid h).2.1 (valid h).2.2 (by change 2 ≤ 8; decide))
end PaperTools.Net.Ray.Grid
