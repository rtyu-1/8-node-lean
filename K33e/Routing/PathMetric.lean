import K33e.Graph.Minor
import K33e.Routing.FlowDual

/-!
# Simple paths and shortest-path prices in an undirected supply graph

Physical edges have identities separate from their endpoints, so parallel
edges can be priced separately. Candidate paths are bounded words in the
edge alphabet, filtered by a vertex simplicity predicate. The key graph
fact is that every walk can be shortened to a simple path using only
allowed edges. Consequently a nonnegative price defines a pseudometric.
-/

namespace K33e.LP

open Lean.Grind

variable {E V R I : Type}

/-- An edge can be traversed in either direction. -/
def Hop (ends : E → V × V) (e : E) (u v : V) : Prop :=
  ends e = (u,v) ∨ ends e = (v,u)

def edgeGraph (edges : List E) (ends : E → V × V) : Graph V :=
  fun u v => ∃ e ∈ edges, Hop ends e u v

def Connected (edges : List E) (ends : E → V × V) : Prop :=
  ∀ u v, Walk (edgeGraph edges ends) (fun _ => True) u v

def touches (ends : E → V × V) (e : E) (u : V) : Prop :=
  (ends e).1 = u ∨ (ends e).2 = u

/-- Each step goes to a different vertex. The starting vertex cannot
occur at either end of a later edge. -/
inductive Simple (edges : List E) (ends : E → V × V) : V → V → List E → Prop where
  | stay {u} : Simple edges ends u u []
  | step {u v z e p} (he : e ∈ edges) (hop : Hop ends e u v) (hne : u ≠ v)
      (tail : Simple edges ends v z p) (fresh : ∀ f ∈ p, ¬ touches ends f u) :
      Simple edges ends u z (e :: p)

section Paths

variable {edges : List E} {ends : E → V × V} {u v z : V} {e : E} {p : List E}

theorem Hop.symm (h : Hop ends e u v) : Hop ends e v u := Or.symm h

theorem Hop.touches_start (h : Hop ends e u v) : touches ends e u := by
  rcases h with h | h <;> simp [touches, h]

theorem edgeGraph_symm (edges : List E) (ends : E → V × V) :
    Undirected (edgeGraph edges ends) := by
  rintro u v ⟨e, he, h⟩
  exact ⟨e, he, h.symm⟩

theorem Simple.subset (h : Simple edges ends u v p) : ∀ e ∈ p, e ∈ edges := by
  induction h with
  | stay => simp
  | step he _ _ _ _ ih =>
    intro e h
    rcases List.mem_cons.mp h with rfl | h
    · exact he
    · exact ih e h

theorem Simple.nodup (h : Simple edges ends u v p) : p.Nodup := by
  induction h with
  | stay => exact .nil
  | step _ hop _ _ fresh ih =>
    exact List.nodup_cons.mpr ⟨fun h => fresh _ h hop.touches_start, ih⟩

/-- If the vertex is already present, take the suffix beginning there. -/
private theorem Simple.suffix (h : Simple edges ends u z p) (x : V)
    (hx : ∃ e ∈ p, touches ends e x) :
    ∃ q, Simple edges ends x z q ∧ ∀ f ∈ q, f ∈ p := by
  induction h with
  | stay => simp at hx
  | @step u v z e p he hop hne tail fresh ih =>
    obtain ⟨f, hf, hfx⟩ := hx
    rcases List.mem_cons.mp hf with rfl | hf
    · have hwhere : x = u ∨ x = v := by
        rcases hop with hh | hh <;> simp only [touches, hh] at hfx <;> grind only
      rcases hwhere with rfl | rfl
      · exact ⟨_, .step he hop hne tail fresh, fun _ h => h⟩
      · exact ⟨p, tail, fun _ h => .tail _ h⟩
    · obtain ⟨q, hq, hsub⟩ := ih ⟨f, hf, hfx⟩
      exact ⟨q, hq, fun e he => .tail _ (hsub e he)⟩

private def supported (edges : List E) (ends : E → V × V) (A : E → Prop) : Graph V :=
  fun u v => ∃ e ∈ edges, A e ∧ Hop ends e u v

private theorem supported_symm (edges : List E) (ends : E → V × V) (A : E → Prop) :
    Undirected (supported edges ends A) := by
  rintro u v ⟨e, he, ha, h⟩
  exact ⟨e, he, ha, h.symm⟩

private theorem Simple.walk (h : Simple edges ends u v p) (A : E → Prop)
    (ha : ∀ e ∈ p, A e) : Walk (supported edges ends A) (fun _ => True) u v := by
  induction h with
  | stay => exact .stay trivial
  | step he hop _ _ _ ih =>
    exact .join (.hop trivial trivial ⟨_, he, ha _ (.head _), hop⟩)
      (ih (fun e h => ha e (.tail _ h)))

/-- Extend a simple path backwards along a walk. When a vertex repeats,
delete the loop by passing to the suffix of the path. -/
private theorem prepend_walk {A : E → Prop}
    (w : Walk (supported edges ends A) (fun _ => True) u v)
    (h : Simple edges ends v z p) (ha : ∀ e ∈ p, A e) :
    ∃ q, Simple edges ends u z q ∧ ∀ e ∈ q, A e := by
  induction w generalizing p with
  | stay => exact ⟨p, h, ha⟩
  | @hop u v _ _ step =>
    obtain ⟨e, he, ae, hop⟩ := step
    by_cases eq : u = v
    · subst u
      exact ⟨p, h, ha⟩
    by_cases used : ∃ f ∈ p, touches ends f u
    · obtain ⟨q, hq, sub⟩ := h.suffix u used
      exact ⟨q, hq, fun f hf => ha f (sub f hf)⟩
    · refine ⟨e :: p, .step he hop eq h (fun f hf ht => used ⟨f, hf, ht⟩), ?_⟩
      intro f hf
      rcases List.mem_cons.mp hf with rfl | hf
      · exact ae
      · exact ha f hf
  | join _ _ ih₁ ih₂ =>
    obtain ⟨q, hq, sub⟩ := ih₂ h ha
    exact ih₁ hq sub

private theorem simple_of_walk {A : E → Prop}
    (w : Walk (supported edges ends A) (fun _ => True) u v) :
    ∃ p, Simple edges ends u v p ∧ ∀ e ∈ p, A e :=
  prepend_walk w .stay (by simp)

theorem walk_iff_simple :
    Walk (edgeGraph edges ends) (fun _ => True) u v ↔ ∃ p, Simple edges ends u v p := by
  constructor
  · intro h
    have w : Walk (supported edges ends (fun _ => True)) (fun _ => True) u v := by
      apply h.project id (fun _ _ => trivial)
      rintro x y _ _ ⟨e, he, hop⟩
      exact .hop trivial trivial ⟨e, he, trivial, hop⟩
    obtain ⟨p, hp, _⟩ := simple_of_walk w
    exact ⟨p, hp⟩
  · rintro ⟨p, hp⟩
    induction hp with
    | stay => exact .stay trivial
    | step he hop _ _ _ ih => exact .join (.hop trivial trivial ⟨_, he, hop⟩) ih

end Paths

/-! A uniform finite enumeration, including the empty path. -/

private def words (alphabet : List E) : Nat → List (List E)
  | 0 => [[]]
  | n + 1 => [] :: alphabet.flatMap (fun e => (words alphabet n).map (List.cons e))

private theorem words_complete (alphabet p : List E) (n : Nat)
    (sub : ∀ e ∈ p, e ∈ alphabet) (hlen : p.length ≤ n) : p ∈ words alphabet n := by
  induction n generalizing p with
  | zero =>
    have : p = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hlen)
    simp [this, words]
  | succ n ih =>
    cases p with
    | nil => exact .head _
    | cons e p =>
      refine .tail _ (List.mem_flatMap.mpr ⟨e, sub e (.head _), List.mem_map.mpr ⟨p, ?_, rfl⟩⟩)
      exact ih p (fun f hf => sub f (.tail e hf)) (Nat.le_of_succ_le_succ hlen)

private theorem nodup_bound (p alphabet : List E) (h : p.Nodup)
    (sub : ∀ e ∈ p, e ∈ alphabet) : p.length ≤ alphabet.length := by
  classical
  induction p generalizing alphabet with
  | nil => exact Nat.zero_le _
  | cons e p ih =>
    obtain ⟨he, hd⟩ := List.nodup_cons.mp h
    have hin := sub e (.head _)
    have lt : (alphabet.erase e).length < alphabet.length := by
      rw [List.length_erase_of_mem hin]
      exact Nat.sub_lt (List.length_pos_of_mem hin) (by decide)
    have le : p.length ≤ (alphabet.erase e).length := by
      apply ih _ hd
      intro f hf
      have ne : f ≠ e := by rintro rfl; exact he hf
      exact (List.mem_erase_of_ne ne).mpr (sub f (.tail e hf))
    exact Nat.lt_of_le_of_lt le lt

noncomputable def routes (edges : List E) (ends : E → V × V) (u v : V) : List (List E) := by
  classical
  exact (words edges edges.length).filter fun p => decide (Simple edges ends u v p)

theorem mem_routes {edges : List E} {ends : E → V × V} {u v : V} {p : List E} :
    p ∈ routes edges ends u v ↔ Simple edges ends u v p := by
  simp only [routes, List.mem_filter, decide_eq_true_eq]
  exact ⟨And.right, fun h => ⟨words_complete edges p _ h.subset
    (nodup_bound p edges h.nodup h.subset), h⟩⟩

private theorem words_nodup {edges : List E} (nd : edges.Nodup) (n : Nat) :
    (words edges n).Nodup := by
  induction n with
  | zero => simp [words]
  | succ n ih =>
    rw [words, List.nodup_cons]
    constructor
    · simp
    · apply List.pairwise_flatMap.mpr
      refine ⟨fun e _ => List.Pairwise.map (List.cons e)
        (fun _ _ ne eq => ne (List.cons.inj eq).2) ih, ?_⟩
      apply List.Pairwise.imp _ nd
      intro e f ne x hx y hy eq
      obtain ⟨p, _, rfl⟩ := List.mem_map.mp hx
      obtain ⟨q, _, rfl⟩ := List.mem_map.mp hy
      exact ne (List.cons.inj eq).1

/-- A physical edge list without repeated identifiers enumerates each simple
path exactly once, including the empty path at a coincident source and sink. -/
theorem routes_nodup {edges : List E} (nd : edges.Nodup)
    (ends : E → V × V) (u v : V) : (routes edges ends u v).Nodup := by
  unfold routes
  exact List.Pairwise.filter _ (words_nodup nd _)

theorem routes_nonempty {edges : List E} {ends : E → V × V} (conn : Connected edges ends)
    (u v : V) : routes edges ends u v ≠ [] := by
  obtain ⟨p, h⟩ := walk_iff_simple.mp (conn u v)
  exact List.ne_nil_of_mem (mem_routes.mpr h)

noncomputable def usesEdge (p : List E) (e : E) : Bool := by
  classical
  exact decide (e ∈ p)

variable [Field R] {edges : List E} {ends : E → V × V} {price : E → R}

noncomputable def cost (edges : List E) (price : E → R) (p : List E) : R :=
  bill edges price (incidence usesEdge p)

theorem incidence_mem {p : List E} {e : E} (h : e ∈ p) :
    incidence (R := R) usesEdge p e = 1 := by simp [incidence, usesEdge, h]

theorem incidence_not_mem {p : List E} {e : E} (h : e ∉ p) :
    incidence (R := R) usesEdge p e = 0 := by simp [incidence, usesEdge, h]

private theorem cost_disjoint (h : ∀ e ∈ edges, e ∉ p) : cost edges price p = 0 := by
  induction edges with
  | nil => rfl
  | cons e edges ih =>
    unfold cost at *
    rw [bill, incidence_not_mem (h e (.head _)), Semiring.mul_zero,
        ih (fun f hf => h f (.tail _ hf)), Semiring.add_zero]

theorem cost_nil (edges : List E) (price : E → R) : cost edges price [] = 0 :=
  cost_disjoint (by simp)

theorem cost_single (nd : edges.Nodup) {e : E} (he : e ∈ edges) :
    cost edges price [e] = price e := by
  induction edges with
  | nil => contradiction
  | cons f edges ih =>
    obtain ⟨hf, ht⟩ := List.nodup_cons.mp nd
    rcases List.mem_cons.mp he with rfl | he
    · have hd : cost edges price [e] = 0 := by
        apply cost_disjoint
        intro a ha hm
        have eq := List.mem_singleton.mp hm
        exact hf (eq ▸ ha)
      change price e * incidence usesEdge [e] e + cost edges price [e] = _
      rw [incidence_mem (.head _), Semiring.mul_one, hd, Semiring.add_zero]
    · have ne : f ∉ [e] := by
        intro hh
        have eq := List.mem_singleton.mp hh
        exact hf (eq.symm ▸ he)
      change price f * incidence usesEdge [e] f + cost edges price [e] = _
      rw [incidence_not_mem ne, Semiring.mul_zero, ih ht he]
      grind only

private theorem bill_sum (edges : List E) (price f g : E → R) :
    bill edges price (fun e => f e + g e) = bill edges price f + bill edges price g := by
  induction edges with
  | nil => simp only [bill]; grind only
  | cons e edges ih => simp only [bill, ih]; grind only

variable [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]

theorem cost_mono (hp : nonneg edges price) {p q : List E} (sub : ∀ e ∈ p, e ∈ q) :
    cost edges price p ≤ cost edges price q := by
  apply bill_mono _ _ _ _ hp
  intro e _
  by_cases he : e ∈ p
  · rw [incidence_mem he, incidence_mem (sub e he)]
    exact Std.le_refl _
  · rw [incidence_not_mem he]
    exact incidence_nonneg _ _ _

theorem cost_union (hp : nonneg edges price) {p q r : List E}
    (sub : ∀ e ∈ r, e ∈ p ∨ e ∈ q) :
    cost edges price r ≤ cost edges price p + cost edges price q := by
  unfold cost
  rw [← bill_sum]
  apply bill_mono _ _ _ _ hp
  intro e _
  have h₁ := incidence_nonneg (R := R) usesEdge p e
  have h₂ := incidence_nonneg (R := R) usesEdge q e
  by_cases he : e ∈ r
  · rw [incidence_mem he]
    rcases sub e he with h | h
    · rw [incidence_mem h]
      grind only
    · rw [incidence_mem h]
      grind only
  · rw [incidence_not_mem he]
    grind only

noncomputable def dist (edges : List E) (ends : E → V × V)
    (price : E → R) (u v : V) : R :=
  minCost edges (routes edges ends u v) usesEdge price

omit [OrderedRing R] in
theorem dist_attained (conn : Connected edges ends) (price : E → R) (u v : V) :
    ∃ p ∈ routes edges ends u v, cost edges price p = dist edges ends price u v :=
  (minCost_spec edges _ usesEdge price (routes_nonempty conn u v)).1

omit [OrderedRing R] in
theorem dist_le_cost (price : E → R) {u v : V} {p : List E}
    (path : Simple edges ends u v p) :
    dist edges ends price u v ≤ cost edges price p := by
  have h := mem_routes.mpr path
  exact (minCost_spec edges _ usesEdge price (List.ne_nil_of_mem h)).2 p h

theorem dist_nonneg (ends : E → V × V) (hp : nonneg edges price) (u v : V) :
    0 ≤ dist edges ends price u v :=
  minCost_nonneg edges _ usesEdge price hp

theorem dist_self (ends : E → V × V) (hp : nonneg edges price) (u : V) :
    dist edges ends price u u = 0 := by
  apply Std.le_antisymm _ (dist_nonneg ends hp u u)
  rw [← cost_nil edges price]
  exact dist_le_cost price .stay

private theorem reverse_bound (conn : Connected edges ends) (hp : nonneg edges price)
    (u v : V) : dist edges ends price v u ≤ dist edges ends price u v := by
  obtain ⟨p, path, h⟩ := dist_attained conn price u v
  have w := (mem_routes.mp path).walk (fun e => e ∈ p) (fun e he => he)
  obtain ⟨q, hq, sub⟩ := simple_of_walk (w.reverse (supported_symm _ _ _))
  rw [← h]
  exact Std.le_trans (dist_le_cost price hq) (cost_mono hp sub)

theorem dist_symm (conn : Connected edges ends) (hp : nonneg edges price) (u v : V) :
    dist edges ends price u v = dist edges ends price v u :=
  Std.le_antisymm (reverse_bound conn hp v u) (reverse_bound conn hp u v)

theorem dist_triangle (conn : Connected edges ends) (hp : nonneg edges price)
    (u v z : V) :
    dist edges ends price u z ≤ dist edges ends price u v + dist edges ends price v z := by
  obtain ⟨p, path₁, h₁⟩ := dist_attained conn price u v
  obtain ⟨q, path₂, h₂⟩ := dist_attained conn price v z
  let A := fun e => e ∈ p ∨ e ∈ q
  have w₁ := (mem_routes.mp path₁).walk A (fun _ he => .inl he)
  have w₂ := (mem_routes.mp path₂).walk A (fun _ he => .inr he)
  obtain ⟨r, hr, sub⟩ := simple_of_walk (w₁.join w₂)
  rw [← h₁, ← h₂]
  exact Std.le_trans (dist_le_cost price hr) (cost_union hp sub)

/-- The distance across an actual edge respects the price charged for it.
An edge identifier occurs only once in the list of physical edges. -/
theorem dist_edge_le (ends : E → V × V) (nd : edges.Nodup) (hp : nonneg edges price)
    {e : E} (he : e ∈ edges) :
    dist edges ends price (ends e).1 (ends e).2 ≤ price e := by
  by_cases h : (ends e).1 = (ends e).2
  · rw [h, dist_self ends hp]
    exact hp e he
  · rw [← cost_single (price := price) nd he]
    exact dist_le_cost price (.step he (.inl rfl) h .stay (by simp))

/-- A concrete path-flow characterization on an undirected supply graph. -/
theorem routing_iff (sessions : List I) (edges : List E) (ends : E → V × V)
    (source sink : I → V) (rate : I → R) (cap : E → R)
    (rates : nonneg sessions rate) (conn : Connected edges ends) :
    path_feasible sessions edges (fun i => routes edges ends (source i) (sink i))
      usesEdge rate cap ↔
    ∀ price, nonneg edges price →
      bill sessions (fun i => dist edges ends price (source i) (sink i)) rate ≤
        bill edges price cap :=
  path_iff sessions edges _ usesEdge rate cap rates
    (fun i _ => routes_nonempty conn (source i) (sink i))

section Enumeration
omit [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]
variable {P : Type}

omit [LE R] in
theorem bill_perm {xs ys : List P} (perm : xs.Perm ys) (w f : P → R) :
    bill xs w f = bill ys w f := by
  induction perm with
  | nil => rfl
  | cons _ _ ih => simp only [bill, ih]
  | swap x y xs => simp only [bill]; grind only
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Reordering path variables preserves both demand equations and the
individual load of every edge. -/
theorem path_feasible_perm (sessions : List I) (edges : List E)
    (paths other : I → List P) (uses : P → E → Bool) (rate : I → R) (cap : E → R)
    (perm : ∀ i ∈ sessions, (paths i).Perm (other i)) :
    path_feasible sessions edges paths uses rate cap ↔
    path_feasible sessions edges other uses rate cap := by
  unfold path_feasible
  apply exists_congr
  intro flow
  have nn : ∀ i ∈ sessions, nonneg (paths i) (flow i) ↔ nonneg (other i) (flow i) := by
    intro i hi
    simp only [nonneg, (perm i hi).mem_iff]
  have delivered : ∀ i ∈ sessions, bill (paths i) (fun _ => 1) (flow i) =
      bill (other i) (fun _ => 1) (flow i) := fun i hi => bill_perm (perm i hi) _ _
  have load : ∀ e : E,
      bill sessions (fun _ => 1) (fun i => bill (paths i) (fun p => incidence uses p e) (flow i)) =
      bill sessions (fun _ => 1) (fun i => bill (other i) (fun p => incidence uses p e) (flow i)) :=
    fun _ => bill_ext sessions _ _ _ (fun i hi => bill_perm (perm i hi) _ _)
  simp only [load]
  constructor
  · rintro ⟨pos, eq, paid⟩
    exact ⟨fun i hi => (nn i hi).mp (pos i hi),
      fun i hi => (delivered i hi).symm.trans (eq i hi), paid⟩
  · rintro ⟨pos, eq, paid⟩
    exact ⟨fun i hi => (nn i hi).mpr (pos i hi),
      fun i hi => (delivered i hi).trans (eq i hi), paid⟩

/-- The canonical LP is equivalent to the LP on any duplicate-free
enumeration of all simple paths for each session. -/
theorem routing_enumeration (sessions : List I) (edges : List E) (ends : E → V × V)
    (source sink : I → V) (paths : I → List (List E)) (nd : edges.Nodup)
    (unique : ∀ i ∈ sessions, (paths i).Nodup)
    (complete : ∀ i ∈ sessions, ∀ p, p ∈ paths i ↔ Simple edges ends (source i) (sink i) p)
    (rate : I → R) (cap : E → R) :
    path_feasible sessions edges (fun i => routes edges ends (source i) (sink i))
      usesEdge rate cap ↔ path_feasible sessions edges paths usesEdge rate cap := by
  classical
  apply path_feasible_perm
  intro i hi
  apply List.perm_iff_count.mpr
  intro p
  rw [(routes_nodup nd ends (source i) (sink i)).count, (unique i hi).count]
  simp only [mem_routes, complete i hi]

end Enumeration
end K33e.LP
