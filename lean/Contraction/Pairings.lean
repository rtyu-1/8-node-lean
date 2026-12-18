import Foundations.RealSetup

/-!
# Fractional matching of the ports of a contraction construction

Operations can share a direction and can be linked cyclically. We expand the
input and output occurrences before indexing the matrix, so even identical
copies of a port can be split differently. Row and column constraints concern
weights only. The entropy inequalities used below follow from the schedule.
-/
noncomputable section

namespace PaperTools.Pairing

open NCC41.Paper NCC41.Paper.Bound NCC41.Paper.Constructive

inductive Op where
  | contract (w : ℝ) (a : Child ℝ) (K L : Bits)
  | separate (w : ℝ) (F : List ℕ) (K L : Bits)

/-- Local graph and bit restrictions. No bound on communication is built in. -/
def Permitted (p : Data ℝ) : Op → Prop
  | .contract w a K L =>
      0 ≤ w ∧ (∀ d ∈ a.dirs, 0 ≤ a.price d) ∧ (∀ i ∈ p.ids, 0 ≤ a.coeff i) ∧
      (∀ i ∈ p.ids, K i = true → L i = true) ∧
      (∀ i ∈ p.ids, K i ≠ L i → a.block (p.src i) ≠ a.block (p.dst i))
  | .separate w F K L =>
      0 ≤ w ∧ F.Nodup ∧ ∀ i ∈ p.ids, K i ≠ L i → p.Separated F i

def LocalBound (p : Data ℝ) : Op → Prop
  | .contract _ a K L =>
    bill p.ids (fun i => a.coeff i * changeBy K L i) p.r ≤
      charge a p.sender p.receiver K L p.q
  | .separate .. => True

def score : Op → ℕ → ℝ
  | .contract w a K L => fun i => w * (a.coeff i * changeBy K L i)
  | .separate w _ K L => fun i => w * changeBy K L i

def beta : List Op → ℕ → ℝ
  | [] => fun _ => 0
  | op :: ops => fun i => score op i + beta ops i

structure Port where
  d : ℕ
  F : List ℕ
  K : Bits
  weight : ℝ

def Port.value (p : Data ℝ) (x : Port) := p.q x.d x.F x.K

def group (w : ℝ) (F : List ℕ) (K : Bits) : List Port :=
  F.map (fun d => ⟨d,F,K,w⟩)

def childPorts (w : ℝ) (a : Child ℝ) (v : ℕ → ℕ) (K : Bits) : List Port :=
  a.dirs.map (fun d => ⟨d,a.boundary (a.block (v d)),K,w * a.price d⟩)

def inputs (p : Data ℝ) : Op → List Port
  | .contract w a K _ => childPorts w a p.receiver K
  | .separate w F K _ => group w F K

def outputs (p : Data ℝ) : Op → List Port
  | .contract w a _ L => childPorts w a p.sender L
  | .separate w F _ L => group w F L

def rootPorts (edges : List (Link ℝ)) : List Port :=
  edges.flatMap (fun e => group e.price e.dirs off)

def supplies (p : Data ℝ) (edges : List (Link ℝ)) (ops : List Op) :=
  rootPorts edges ++ ops.flatMap (outputs p)

def demands (p : Data ℝ) (ops : List Op) := ops.flatMap (inputs p)

def Compatible (p : Data ℝ) (x y : Port) : Prop :=
  x.d = y.d ∧ (∀ v, p.comp y.d y.F v → p.comp x.d x.F v) ∧
    ∀ i ∈ p.ids, p.comp y.d y.F (p.src i) → x.K i = true → y.K i = true

def Free (p : Data ℝ) (y : Port) : Prop :=
  ∀ i ∈ p.ids, p.comp y.d y.F (p.src i) → y.K i = true

/-- The matrix is indexed by occurrences, not by port labels. Unmatched
demand is permitted only where every local source is revealed. -/
structure Matrix (p : Data ℝ) (xs ys : List Port) where
  weight : Fin xs.length → Fin ys.length → ℝ
  nonneg : ∀ i j, 0 ≤ weight i j
  row : ∀ i, ∑ j, weight i j ≤ (xs.get i).weight
  col : ∀ j, ∑ i, weight i j ≤ (ys.get j).weight
  support : ∀ i j, 0 < weight i j → Compatible p (xs.get i) (ys.get j)
  slack : ∀ j, (∑ i, weight i j) < (ys.get j).weight → Free p (ys.get j)

abbrev Matching (p : Data ℝ) (edges : List (Link ℝ)) (ops : List Op) :=
  Matrix p (supplies p edges ops) (demands p ops)

private theorem given_eq (p : Data ℝ) (K L : Bits) (ids : List ℕ)
    (same : ∀ i ∈ ids, K i = L i) : p.given K ids = p.given L ids := by
  induction ids with
  | nil => rfl
  | cons i ids ih =>
    rw [Data.given, Data.given, same i (by simp),
      ih (fun j hj => same j (List.mem_cons_of_mem _ hj))]

/-- Only actual session indices can affect the charge. -/
private theorem trim (p : Data ℝ) (run : p.Schedule) (d : ℕ) (F : List ℕ) (K : Bits) :
    p.q d F (fun i => if i ∈ p.ids then K i else true) = p.q d F K := by
  unfold Data.q
  apply congrArg List.sum
  apply List.map_congr_left
  intro t _
  rw [run.shape, run.shape]
  have hs : ∀ i ∈ p.ids,
      run.visible d F (fun j => if j ∈ p.ids then K j else true) i = run.visible d F K i := by
    intro i hi
    apply Bool.eq_iff_iff.mpr
    rw [run.visible_iff, run.visible_iff, run.unknown_iff, run.unknown_iff, if_pos hi]
  rw [given_eq p _ _ p.ids hs]

theorem compatible_value {p : Data ℝ} (run : p.Schedule) {x y : Port}
    (ok : Compatible p x y) : Port.value p y ≤ Port.value p x := by
  rcases x with ⟨d,G,L,_⟩
  rcases y with ⟨e,F,K,_⟩
  rcases ok with ⟨de,cc,src⟩
  change d = e at de
  subst e
  change p.q d F K ≤ p.q d G L
  rw [← trim p run d F K]
  apply p.pairing run.entropy cc
  intro i h hl
  split
  · exact src i (by assumption) h hl
  · rfl

theorem free_value {p : Data ℝ} (run : p.Schedule) {y : Port}
    (ok : Free p y) : Port.value p y = 0 := by
  unfold Port.value
  rw [← trim p run y.d y.F y.K]
  apply p.free run.entropy
  intro i h
  split
  · exact ok i (by assumption) h
  · rfl

def amount (p : Data ℝ) (xs : List Port) :=
  (xs.map fun x => x.weight * Port.value p x).sum

private theorem by_index (p : Data ℝ) (xs : List Port) :
    amount p xs = ∑ i, (xs.get i).weight * Port.value p (xs.get i) := by
  let f := fun x : Port => x.weight * Port.value p x
  calc
    amount p xs = ((List.ofFn xs.get).map f).sum := by rw [List.ofFn_get]; rfl
    _ = _ := by rw [List.map_ofFn, List.sum_ofFn]; rfl

theorem matched {p : Data ℝ} (run : p.Schedule) {xs ys : List Port}
    (m : Matrix p xs ys) : amount p ys ≤ amount p xs := by
  rw [by_index, by_index]
  calc
    _ = ∑ j, ∑ i, m.weight i j * Port.value p (ys.get j) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [← Finset.sum_mul]
      rcases (m.col j).eq_or_lt with eq | h
      · rw [eq]
      · rw [free_value run (m.slack j h), mul_zero, mul_zero]
    _ ≤ ∑ j, ∑ i, m.weight i j * Port.value p (xs.get i) := by
      apply Finset.sum_le_sum
      intro j _
      apply Finset.sum_le_sum
      intro i _
      rcases (m.nonneg i j).eq_or_lt with eq | pos
      · rw [← eq, zero_mul, zero_mul]
      · exact mul_le_mul_of_nonneg_left (compatible_value run (m.support i j pos)) pos.le
    _ ≤ _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_le_sum
      intro i _
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (m.row i) (p.qNonneg run.entropy _ _ _)

private theorem append (p : Data ℝ) (xs ys : List Port) :
    amount p (xs ++ ys) = amount p xs + amount p ys := by
  simp only [amount, List.map_append, List.sum_append]

private theorem group_amount (p : Data ℝ) (w : ℝ) (F : List ℕ) (K : Bits) :
    amount p (group w F K) = w * joint F K p.q := by
  simp only [amount, group, Port.value, List.map_map, Function.comp_def, joint,
    List.sum_map_mul_left]

private theorem root_amount (p : Data ℝ) (edges : List (Link ℝ)) :
    amount p (rootPorts edges) = initial edges p.q := by
  induction edges with
  | nil => rfl
  | cons e es ih =>
    change amount p (group e.price e.dirs off ++ rootPorts es) =
      e.price * joint e.dirs off p.q + initial es p.q
    rw [append, group_amount, ih]

private theorem child_amount (p : Data ℝ) (w : ℝ) (a : Child ℝ) (K L : Bits) :
    amount p (childPorts w a p.receiver K) - amount p (childPorts w a p.sender L) =
      w * charge a p.sender p.receiver K L p.q := by
  simp only [amount, childPorts, Port.value, charge, List.map_map, Function.comp_def]
  induction a.dirs with
  | nil => simp
  | cons d ds ih =>
    simp only [List.map_cons, List.sum_cons]
    linarith only [ih]

theorem operation {p : Data ℝ} (run : p.Schedule) (op : Op)
    (ok : Permitted p op) (h : LocalBound p op) :
    bill p.ids (score op) p.r ≤ amount p (inputs p op) - amount p (outputs p op) := by
  cases op with
  | separate w F K L =>
    obtain ⟨hw,nodup,cut⟩ := ok
    change bill p.ids (fun i => w * changeBy K L i) p.r ≤
      amount p (group w F K) - amount p (group w F L)
    rw [group_amount, group_amount, ← mul_sub, billScale]
    exact mul_le_mul_of_nonneg_left
      (le_of_eq (eq_sub_of_add_eq (p.separation run.entropy F K L nodup cut))) hw
  | contract w a K L =>
    change bill p.ids (fun i => w * (a.coeff i * changeBy K L i)) p.r ≤
      amount p (childPorts w a p.receiver K) - amount p (childPorts w a p.sender L)
    rw [child_amount, billScale]
    exact mul_le_mul_of_nonneg_left h ok.1

theorem operations {p : Data ℝ} (run : p.Schedule) (ops : List Op)
    (ok : ∀ op ∈ ops, Permitted p op) (h : ∀ op ∈ ops, LocalBound p op) :
    bill p.ids (beta ops) p.r ≤
      amount p (demands p ops) - amount p (ops.flatMap (outputs p)) := by
  induction ops with
  | nil => rw [beta, bill0]; simp [amount, demands]
  | cons op ops ih =>
    have head := operation run op (ok op (by simp)) (h op (by simp))
    have tail := ih (fun a ha => ok a (List.mem_cons_of_mem _ ha))
      (fun a ha => h a (List.mem_cons_of_mem _ ha))
    change bill p.ids (fun i => score op i + beta ops i) p.r ≤
      amount p (inputs p op ++ demands p ops) -
      amount p (outputs p op ++ ops.flatMap (outputs p))
    rw [billSum, append, append]
    linarith only [head,tail]

/-- The local inequalities and fractional matching suffice even for
a cyclic construction. There is no global accounting hypothesis. -/
theorem combine {p : Data ℝ} {edges : List (Link ℝ)} {ops : List Op}
    (run : p.Schedule) (legal : ∀ op ∈ ops, Permitted p op)
    (localBounds : ∀ op ∈ ops, LocalBound p op) (pairs : Matching p edges ops) :
    bill p.ids (beta ops) p.r ≤ edgeTotal p edges := by
  have le := matched run pairs
  unfold supplies at le
  rw [append, root_amount, initialEq p run.entropy] at le
  exact le_trans (operations run ops legal localBounds) (sub_le_iff_le_add.mpr le)

#print axioms matched
#print axioms combine
end PaperTools.Pairing
