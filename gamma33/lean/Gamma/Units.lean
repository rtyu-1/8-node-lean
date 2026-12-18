import Gamma.State

/-! Directed coordinates for certificate rows. Removing one set bit at
a time rejects repeated indices and missing or extra bits. For the cost
row the support arrays are expanded in both orientations. -/

noncomputable section
open scoped Classical
namespace PaperTools.Net.Gamma
open NCC41.Metric

variable {m : NCC41.Metric}

/-- Consume the indicated bits. The order is immaterial. -/
def bitsOK : ℕ → List ℕ → Bool
  | q, [] => q == 0
  | q, j :: js => q.testBit j && bitsOK (q ^^^ (1 <<< j)) js

private theorem one_bit (i j : ℕ) :
    (1 <<< i : ℕ).testBit j = decide (i = j) := by
  rw [Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow]

private theorem peel (H : Rank) (s : Tape) (b : ℕ) {q j : ℕ} (set : q.testBit j = true) :
    total H (sel b q) s =
    total H (sel b (1 <<< j)) s + total H (sel b (q ^^^ (1 <<< j))) s := by
  unfold total
  rw [← List.sum_map_add]
  apply congrArg List.sum
  apply List.map_congr_left
  intro a _
  by_cases h : j = key b a.src a.dst
  · subst j
    simp only [sel,Nat.testBit_xor,one_bit]
    simp [set]
  · simp only [sel,Nat.testBit_xor,one_bit]
    simp [h]

theorem State.units_expand (c : State m) {q : ℕ} {js : List ℕ} (h : bitsOK q js = true) :
    c.units q = (js.map fun j => c.units (1 <<< j)).sum := by
  induction js generalizing q with
  | nil =>
    have e : q = 0 := beq_iff_eq.mp h
    subst q
    simp [units,total,sel]
  | cons j js ih =>
    rw [bitsOK, Bool.and_eq_true] at h
    rw [List.map_cons,List.sum_cons,← ih h.2]
    unfold units
    rw [peel c.H c.s 0 h.1,peel c.H c.p 256 h.1]
    ac_rfl

def factor (m : NCC41.Metric) (e : ℕ × ℕ × ℕ) : ℤ :=
  if e.1 = 256 then (m.dist e.2.1 e.2.2 : ℤ) else -(m.dist e.2.1 e.2.2 : ℤ)

private theorem both_mem {ps : Array (ℕ × ℕ)} {u v : ℕ} :
    (u,v) ∈ oriented ps ↔ Link ps u v := by
  simp only [oriented,List.mem_flatMap,Array.mem_toList_iff,List.mem_cons,List.not_mem_nil,
    or_false,Link]
  constructor
  · rintro ⟨⟨i,j⟩,h,eq|eq⟩
    · cases eq; exact .inl h
    · change (u,v) = (j,i) at eq
      cases eq; exact .inr h
  · exact fun h => h.elim (fun f => ⟨_,f,.inl rfl⟩) (fun b => ⟨_,b,.inr rfl⟩)

private theorem both_unique {ps : Array (ℕ × ℕ)} (nd : ps.toList.Nodup)
    (ord : ∀ i j, (i,j) ∈ ps → i < j) : (oriented ps).Nodup := by
  have aux (l : List (ℕ × ℕ)) (nodup : l.Nodup) (valid : ∀ a ∈ l, a.1 < a.2) :
      (l.flatMap fun e => [e,e.swap]).Nodup := by
    induction l with
    | nil => simp
    | cons a l ih =>
      obtain ⟨neq,rest⟩ := List.nodup_cons.mp nodup
      have lt := valid a List.mem_cons_self
      have tail := fun b hb => valid b (List.mem_cons_of_mem _ hb)
      rw [List.flatMap_cons,List.nodup_append]
      refine ⟨?_,ih rest tail,?_⟩
      · have ne : a ≠ a.swap := fun e => lt.ne (congrArg Prod.fst e)
        simp [ne]
      · intro x hx y hy
        obtain ⟨b,hb,hby⟩ := List.mem_flatMap.mp hy
        have blt := tail b hb
        have ab : a ≠ b := fun eq => neq (eq ▸ hb)
        have ba : a ≠ b.swap := by
          intro eq
          rw [eq] at lt
          exact blt.not_gt lt
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hx hby
        rcases hx with rfl | rfl <;> rcases hby with rfl | rfl
        · exact ab
        · exact ba
        · exact fun eq => ba (congrArg Prod.swap eq)
        · exact fun eq => ab (congrArg Prod.swap eq)
  exact aux _ nd (fun a ha => ord _ _ (Array.mem_toList_iff.mp ha))

theorem State.pairs_unique (c : State m) : (pairs m).Nodup := by
  unfold pairs
  rw [List.nodup_append]
  constructor
  · exact List.Nodup.map (fun _ _ h => (Prod.mk.inj h).2)
      (both_unique c.valid.demands_nodup (fun i j h => ((c.valid.demands_iff i j).mp h).1))
  constructor
  · exact List.Nodup.map (fun _ _ h => (Prod.mk.inj h).2)
      (both_unique c.valid.edges_nodup (fun i j h => ((c.valid.edges_iff i j).mp h).1))
  · intro a ha b hb
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp hb
    simp

private theorem extent {ps : Array (ℕ × ℕ)} {u v : ℕ}
    (ord : ∀ i j, (i,j) ∈ ps → i < j ∧ j < m.n)
    (link : Link ps u v) : u < m.n ∧ v < m.n := by
  rcases link with f | b
  · obtain ⟨lt,hv⟩ := ord _ _ f
    exact ⟨lt.trans hv,hv⟩
  · obtain ⟨lt,hu⟩ := ord _ _ b
    exact ⟨hu,lt.trans hu⟩

theorem State.bounds (c : State m) {e : ℕ × ℕ × ℕ} (he : e ∈ pairs m) :
    (e.1 = 0 ∨ e.1 = 256) ∧ e.2.1 < m.n ∧ e.2.2 < m.n := by
  rcases List.mem_append.mp he with src | transmit
  · obtain ⟨⟨u,v⟩,h,rfl⟩ := List.mem_map.mp src
    exact ⟨.inl rfl, extent (fun i j q =>
      let k := (c.valid.demands_iff i j).mp q
      ⟨k.1,k.2.1⟩) (both_mem.mp h)⟩
  · obtain ⟨⟨u,v⟩,h,rfl⟩ := List.mem_map.mp transmit
    exact ⟨.inr rfl, extent (fun i j q =>
      let k := (c.valid.edges_iff i j).mp q
      ⟨k.1,k.2.1⟩) (both_mem.mp h)⟩

theorem State.key_eq (c : State m) (size : m.n ≤ 16) {x y : ℕ × ℕ × ℕ}
    (hx : x ∈ pairs m) (hy : y ∈ pairs m) :
    key x.1 x.2.1 x.2.2 = key y.1 y.2.1 y.2.2 ↔ x = y := by
  constructor
  · have a := c.bounds hx
    have b := c.bounds hy
    unfold key
    intro eq
    exact Prod.ext (by omega) (Prod.ext (by omega) (by omega))
  · rintro rfl; rfl

private theorem one_weight {l : List (ℕ × ℕ × ℕ)} {e : ℕ × ℕ × ℕ}
    (h : l.Nodup) (mem : e ∈ l) (w : ℝ) :
    (l.map fun b => if b = e then w else 0).sum = w := by
  have none (xs : List (ℕ × ℕ × ℕ)) (h : e ∉ xs) :
      (xs.map fun b => if b = e then w else 0).sum = 0 := by
    induction xs with
    | nil => rfl
    | cons a xs ih =>
      have rest : e ∉ xs := fun t => h (List.mem_cons_of_mem _ t)
      have ne : a ≠ e := fun t => h (t ▸ List.mem_cons_self)
      rw [List.map_cons,List.sum_cons,if_neg ne,ih rest,zero_add]
  induction l with
  | nil => cases mem
  | cons a l ih =>
    obtain ⟨out,nd⟩ := List.nodup_cons.mp h
    rw [List.map_cons,List.sum_cons]
    by_cases same : a = e
    · subst a
      rw [if_pos rfl,none l out,add_zero]
    · rw [if_neg same,zero_add]
      exact ih nd ((List.mem_cons.mp mem).resolve_left (Ne.symm same))

private theorem negative (l : Tape) (f : Packet → ℝ) :
    (l.map (fun a => -(f a))).sum = -(l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,ih,neg_add]

private theorem collect (c : State m) (size : m.n ≤ 16) (l : Tape) (b : ℕ)
    (ok : ∀ a ∈ l, (b,a.src,a.dst) ∈ pairs m) :
    ((pairs m).map fun e => (factor m e : ℝ) *
      total c.H (sel b (1 <<< key e.1 e.2.1 e.2.2)) l).sum =
    (l.map fun a => (factor m (b,a.src,a.dst) : ℝ) * c.H a.msg).sum := by
  induction l with
  | nil => simp [total]
  | cons a l ih =>
    have rest := ih (fun i hi => ok i (List.mem_cons_of_mem _ hi))
    have ha := ok a List.mem_cons_self
    simp only [total,List.map_cons,List.sum_cons,mul_add,List.sum_map_add] at rest ⊢
    rw [rest]
    apply congrArg (· + _)
    refine Eq.trans ?_ (one_weight c.pairs_unique ha ((factor m (b,a.src,a.dst) : ℝ) * c.H a.msg))
    apply congrArg List.sum
    apply List.map_congr_left
    intro e he
    have eq : sel b (1 <<< key e.1 e.2.1 e.2.2) a ↔ e = (b,a.src,a.dst) := by
      rw [sel,one_bit,decide_eq_true_eq]
      exact c.key_eq size he ha
    by_cases same : e = (b,a.src,a.dst)
    · rw [if_pos (eq.mpr same),if_pos same,same]
    · rw [if_neg (mt eq.mp same),if_neg same,mul_zero]

theorem State.gap (c : State m) (size : m.n ≤ 16) :
    cost c.H (fun u v => (m.dist u v : ℝ)) c.p -
      cost c.H (fun u v => (m.dist u v : ℝ)) c.s =
    ((pairs m).map fun e => (factor m e : ℝ) * c.units (1 <<< key e.1 e.2.1 e.2.2)).sum := by
  have hs : ∀ a ∈ c.s, (0,a.src,a.dst) ∈ pairs m := by
    intro a ha
    exact List.mem_append.mpr (.inl (List.mem_map.mpr ⟨_,both_mem.mpr (c.hs a ha),rfl⟩))
  have hp : ∀ a ∈ c.p, (256,a.src,a.dst) ∈ pairs m := by
    intro a ha
    exact List.mem_append.mpr (.inr (List.mem_map.mpr ⟨_,both_mem.mpr (c.hp a ha),rfl⟩))
  simp only [units,mul_add,List.sum_map_add]
  rw [collect c size c.s 0 hs,collect c size c.p 256 hp]
  simp only [factor,show (0:ℕ) ≠ 256 by decide,if_false,if_true,Int.cast_neg,
    Int.cast_natCast,neg_mul,negative,cost,sub_eq_add_neg,add_comm]

end PaperTools.Net.Gamma
