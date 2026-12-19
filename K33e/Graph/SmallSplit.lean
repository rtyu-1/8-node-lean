import K33e.Graph.SplitCertificate

/-! SmallSplit. Each list of neighbours is checked against the two
split-degree conditions and the old star. The remaining finite checks
are evaluated by Lean's kernel. -/

namespace K33e.Split

universe u
variable {V : Type u} {G : Graph V} {b : V}

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000

private theorem k5zero_cases {f : Fin 5 → V} (s : Split K5 G 0 f b) :
    Covers G 0 f b [1, 2] [3, 4] ∨
    Covers G 0 f b [1, 3] [2, 4] ∨
    Covers G 0 f b [2, 3] [1, 4] ∨
    Covers G 0 f b [1, 4] [2, 3] ∨
    Covers G 0 f b [2, 4] [1, 3] ∨
    Covers G 0 f b [3, 4] [1, 2] := by
  have sides (P : Fin 5 → Prop) (hp : ∀ x, x ≠ 0 → P x → K5 0 x)
      (hex : ∃ x y : Fin 5, x ≠ 0 ∧ y ≠ 0 ∧ x ≠ y ∧ P x ∧ P y) :
      (P 1 ∧ P 2) ∨ (P 1 ∧ P 3) ∨ (P 1 ∧ P 4) ∨
      (P 2 ∧ P 3) ∨ (P 2 ∧ P 4) ∨ (P 3 ∧ P 4) := by
    obtain ⟨x, y, hx, hy, hxy, px, py⟩ := hex
    have near : ∀ z, K5 0 z → z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4 := by decide
    have ax := near x (hp x hx px)
    have ay := near y (hp y hy py)
    clear near hp
    grind
  have left := sides (fun x => G (f 0) (f x)) (fun _ h e => (s.star h).mpr (.inl e)) s.left
  have right := sides (fun x => G b (f x)) (fun _ h e => (s.star h).mpr (.inr e)) s.right
  have h1 := (s.star (x := 1) (by decide)).mp (by decide)
  have h2 := (s.star (x := 2) (by decide)).mp (by decide)
  have h3 := (s.star (x := 3) (by decide)).mp (by decide)
  have h4 := (s.star (x := 4) (by decide)).mp (by decide)
  simp +decide [Covers]
  grind

theorem k5zero {f : Fin 5 → V} (s : Split K5 G 0 f b)
    (sym : Undirected G) :
    Minor J G := by
  rcases k5zero_cases s with h | h | h | h | h | h
  · exact s.obstruction sym [1, 2] [3, 4] h
      (shores (some 3) (some 4) (some 0) (some 2) none (some 1)) none none (by decide)
  · exact s.obstruction sym [1, 3] [2, 4] h
      (shores (some 2) (some 4) (some 0) (some 3) none (some 1)) none none (by decide)
  · exact s.obstruction sym [2, 3] [1, 4] h
      (shores (some 1) (some 4) (some 0) (some 3) none (some 2)) none none (by decide)
  · exact s.obstruction sym [1, 4] [2, 3] h
      (shores (some 2) (some 3) (some 0) (some 4) none (some 1)) none none (by decide)
  · exact s.obstruction sym [2, 4] [1, 3] h
      (shores (some 1) (some 3) (some 0) (some 4) none (some 2)) none none (by decide)
  · exact s.obstruction sym [3, 4] [1, 2] h
      (shores (some 1) (some 2) (some 0) (some 4) none (some 3)) none none (by decide)

theorem k5 {i : Fin 5} {f : Fin 5 → V} (s : Split K5 G i f b)
    (sym : Undirected G) :
    Minor J G := by
  have all : ∀ x : Fin 5, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by decide
  rcases all i with rfl | rfl | rfl | rfl | rfl
  · exact k5zero s sym
  · exact k5zero (s.relabel 0 (List.get [1, 0, 2, 3, 4]) rfl (by decide)) sym
  · exact k5zero (s.relabel 0 (List.get [2, 0, 1, 3, 4]) rfl (by decide)) sym
  · exact k5zero (s.relabel 0 (List.get [3, 0, 1, 2, 4]) rfl (by decide)) sym
  · exact k5zero (s.relabel 0 (List.get [4, 0, 1, 2, 3]) rfl (by decide)) sym

private theorem k5ezero_cases {f : Fin 5 → V} (s : Split K5e G 0 f b) :
    Covers G 0 f b [1, 2] [3, 4] ∨
    Covers G 0 f b [1, 3] [2, 4] ∨
    Covers G 0 f b [2, 3] [1, 4] ∨
    Covers G 0 f b [1, 4] [2, 3] ∨
    Covers G 0 f b [2, 4] [1, 3] ∨
    Covers G 0 f b [3, 4] [1, 2] := by
  have sides (P : Fin 5 → Prop) (hp : ∀ x, x ≠ 0 → P x → K5e 0 x)
      (hex : ∃ x y : Fin 5, x ≠ 0 ∧ y ≠ 0 ∧ x ≠ y ∧ P x ∧ P y) :
      (P 1 ∧ P 2) ∨ (P 1 ∧ P 3) ∨ (P 1 ∧ P 4) ∨
      (P 2 ∧ P 3) ∨ (P 2 ∧ P 4) ∨ (P 3 ∧ P 4) := by
    obtain ⟨x, y, hx, hy, hxy, px, py⟩ := hex
    have near : ∀ z, K5e 0 z → z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4 := by decide
    have ax := near x (hp x hx px)
    have ay := near y (hp y hy py)
    clear near hp
    grind
  have left := sides (fun x => G (f 0) (f x)) (fun _ h e => (s.star h).mpr (.inl e)) s.left
  have right := sides (fun x => G b (f x)) (fun _ h e => (s.star h).mpr (.inr e)) s.right
  have h1 := (s.star (x := 1) (by decide)).mp (by decide)
  have h2 := (s.star (x := 2) (by decide)).mp (by decide)
  have h3 := (s.star (x := 3) (by decide)).mp (by decide)
  have h4 := (s.star (x := 4) (by decide)).mp (by decide)
  simp +decide [Covers]
  grind

theorem k5ezero {f : Fin 5 → V} (s : Split K5e G 0 f b)
    (sym : Undirected G) :
    Minor J G := by
  rcases k5ezero_cases s with h | h | h | h | h | h
  · exact s.obstruction sym [1, 2] [3, 4] h
      (shores (some 3) (some 4) (some 0) (some 2) none (some 1)) none none (by decide)
  · exact s.obstruction sym [1, 3] [2, 4] h
      (shores (some 0) (some 2) (some 4) (some 1) none (some 3)) none none (by decide)
  · exact s.obstruction sym [2, 3] [1, 4] h
      (shores (some 0) (some 1) (some 4) (some 2) none (some 3)) none none (by decide)
  · exact s.obstruction sym [1, 4] [2, 3] h
      (shores (some 0) (some 2) (some 3) (some 1) none (some 4)) none none (by decide)
  · exact s.obstruction sym [2, 4] [1, 3] h
      (shores (some 0) (some 1) (some 3) (some 2) none (some 4)) none none (by decide)
  · exact s.obstruction sym [3, 4] [1, 2] h
      (shores (some 1) (some 2) (some 0) (some 4) none (some 3)) none none (by decide)

private theorem k5ethree_cases {f : Fin 5 → V} (s : Split K5e G 3 f b) :
    Covers G 3 f b [0, 1] [0, 2] ∨
    Covers G 3 f b [0, 1] [1, 2] ∨
    Covers G 3 f b [0, 2] [0, 1] ∨
    Covers G 3 f b [0, 2] [1, 2] ∨
    Covers G 3 f b [1, 2] [0, 1] ∨
    Covers G 3 f b [1, 2] [0, 2] := by
  have sides (P : Fin 5 → Prop) (hp : ∀ x, x ≠ 3 → P x → K5e 3 x)
      (hex : ∃ x y : Fin 5, x ≠ 3 ∧ y ≠ 3 ∧ x ≠ y ∧ P x ∧ P y) :
      (P 0 ∧ P 1) ∨ (P 0 ∧ P 2) ∨ (P 1 ∧ P 2) := by
    obtain ⟨x, y, hx, hy, hxy, px, py⟩ := hex
    have near : ∀ z, K5e 3 z → z = 0 ∨ z = 1 ∨ z = 2 := by decide
    have ax := near x (hp x hx px)
    have ay := near y (hp y hy py)
    clear near hp
    grind
  have left := sides (fun x => G (f 3) (f x)) (fun _ h e => (s.star h).mpr (.inl e)) s.left
  have right := sides (fun x => G b (f x)) (fun _ h e => (s.star h).mpr (.inr e)) s.right
  have h0 := (s.star (x := 0) (by decide)).mp (by decide)
  have h1 := (s.star (x := 1) (by decide)).mp (by decide)
  have h2 := (s.star (x := 2) (by decide)).mp (by decide)
  simp +decide [Covers]
  grind

theorem k5ethree {f : Fin 5 → V} (s : Split K5e G 3 f b)
    (sym : Undirected G) :
    Minor J G := by
  rcases k5ethree_cases s with h | h | h | h | h | h
  · exact s.obstruction sym [0, 1] [0, 2] h
      (shores (some 0) (some 1) none (some 2) (some 3) (some 4)) none none (by decide)
  · exact s.obstruction sym [0, 1] [1, 2] h
      (shores (some 0) (some 1) none (some 2) (some 3) (some 4)) none none (by decide)
  · exact s.obstruction sym [0, 2] [0, 1] h
      (shores (some 0) (some 1) (some 3) (some 2) none (some 4)) none none (by decide)
  · exact s.obstruction sym [0, 2] [1, 2] h
      (shores (some 0) (some 2) none (some 1) (some 3) (some 4)) none none (by decide)
  · exact s.obstruction sym [1, 2] [0, 1] h
      (shores (some 0) (some 1) (some 3) (some 2) none (some 4)) none none (by decide)
  · exact s.obstruction sym [1, 2] [0, 2] h
      (shores (some 0) (some 2) (some 3) (some 1) none (some 4)) none none (by decide)

theorem k5e {i : Fin 5} {f : Fin 5 → V} (s : Split K5e G i f b)
    (sym : Undirected G) :
    Minor J G := by
  have all : ∀ x : Fin 5, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by decide
  rcases all i with rfl | rfl | rfl | rfl | rfl
  · exact k5ezero s sym
  · exact k5ezero (s.relabel 0 (List.get [1, 0, 2, 3, 4]) rfl (by decide)) sym
  · exact k5ezero (s.relabel 0 (List.get [2, 0, 1, 3, 4]) rfl (by decide)) sym
  · exact k5ethree s sym
  · exact k5ethree (s.relabel 3 (List.get [0, 1, 2, 4, 3]) rfl (by decide)) sym

private theorem prismzero_cases {f : Fin 6 → V} (s : Split Prism G 0 f b) :
    Covers G 0 f b [1, 2] [1, 3] ∨
    Covers G 0 f b [1, 2] [2, 3] ∨
    Covers G 0 f b [1, 3] [1, 2] ∨
    Covers G 0 f b [1, 3] [2, 3] ∨
    Covers G 0 f b [2, 3] [1, 2] ∨
    Covers G 0 f b [2, 3] [1, 3] := by
  have sides (P : Fin 6 → Prop) (hp : ∀ x, x ≠ 0 → P x → Prism 0 x)
      (hex : ∃ x y : Fin 6, x ≠ 0 ∧ y ≠ 0 ∧ x ≠ y ∧ P x ∧ P y) :
      (P 1 ∧ P 2) ∨ (P 1 ∧ P 3) ∨ (P 2 ∧ P 3) := by
    obtain ⟨x, y, hx, hy, hxy, px, py⟩ := hex
    have near : ∀ z, Prism 0 z → z = 1 ∨ z = 2 ∨ z = 3 := by decide
    have ax := near x (hp x hx px)
    have ay := near y (hp y hy py)
    clear near hp
    grind
  have left := sides (fun x => G (f 0) (f x)) (fun _ h e => (s.star h).mpr (.inl e)) s.left
  have right := sides (fun x => G b (f x)) (fun _ h e => (s.star h).mpr (.inr e)) s.right
  have h1 := (s.star (x := 1) (by decide)).mp (by decide)
  have h2 := (s.star (x := 2) (by decide)).mp (by decide)
  have h3 := (s.star (x := 3) (by decide)).mp (by decide)
  simp +decide [Covers]
  grind

theorem prismzero {f : Fin 6 → V} (s : Split Prism G 0 f b)
    (sym : Undirected G) :
    Minor J G := by
  rcases prismzero_cases s with h | h | h | h | h | h
  · exact s.obstruction sym [1, 2] [1, 3] h
      (shores (some 1) (some 3) (some 0) (some 2) none (some 4)) (some 2) (some 5) (by decide)
  · exact s.obstruction sym [1, 2] [2, 3] h
      (shores (some 2) (some 3) (some 0) (some 1) none (some 5)) (some 1) (some 4) (by decide)
  · exact s.obstruction sym [1, 3] [1, 2] h
      (shores (some 0) (some 2) (some 4) (some 1) (some 5) none) (some 0) (some 3) (by decide)
  · exact s.obstruction sym [1, 3] [2, 3] h
      (shores (some 0) (some 5) none (some 2) (some 3) (some 4)) (some 0) (some 1) (by decide)
  · exact s.obstruction sym [2, 3] [1, 2] h
      (shores (some 0) (some 1) (some 5) (some 2) (some 4) none) (some 0) (some 3) (by decide)
  · exact s.obstruction sym [2, 3] [1, 3] h
      (shores (some 0) (some 4) none (some 1) (some 3) (some 5)) (some 0) (some 2) (by decide)

theorem prism {i : Fin 6} {f : Fin 6 → V} (s : Split Prism G i f b)
    (sym : Undirected G) :
    Minor J G := by
  have all : ∀ x : Fin 6, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 := by decide
  rcases all i with rfl | rfl | rfl | rfl | rfl | rfl
  · exact prismzero s sym
  · exact prismzero (s.relabel 0 (List.get [1, 0, 2, 4, 3, 5]) rfl (by decide)) sym
  · exact prismzero (s.relabel 0 (List.get [2, 0, 1, 5, 3, 4]) rfl (by decide)) sym
  · exact prismzero (s.relabel 0 (List.get [3, 4, 5, 0, 1, 2]) rfl (by decide)) sym
  · exact prismzero (s.relabel 0 (List.get [4, 3, 5, 1, 0, 2]) rfl (by decide)) sym
  · exact prismzero (s.relabel 0 (List.get [5, 3, 4, 2, 0, 1]) rfl (by decide)) sym

end K33e.Split
