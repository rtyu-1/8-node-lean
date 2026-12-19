import K33e.Graph.SplitCertificate

/-! SplitHub. Each list of neighbours is checked against the two
split-degree conditions and the old star. The remaining finite checks
are evaluated by Lean's kernel. -/

namespace K33e.Split

universe u
variable {V : Type u} {G : Graph V} {b : V}

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000

private theorem wheel5hub_cases {f : Fin 6 → V} (s : Split Wheel5 G 5 f b) :
    Covers G 5 f b [0, 1] [2, 3, 4] ∨
    Covers G 5 f b [0, 2] [1, 3, 4] ∨
    Covers G 5 f b [1, 2] [0, 3, 4] ∨
    Covers G 5 f b [0, 1, 2] [3, 4] ∨
    Covers G 5 f b [0, 3] [1, 2, 4] ∨
    Covers G 5 f b [1, 3] [0, 2, 4] ∨
    Covers G 5 f b [0, 1, 3] [2, 4] ∨
    Covers G 5 f b [2, 3] [0, 1, 4] ∨
    Covers G 5 f b [0, 2, 3] [1, 4] ∨
    Covers G 5 f b [1, 2, 3] [0, 4] ∨
    Covers G 5 f b [0, 4] [1, 2, 3] ∨
    Covers G 5 f b [1, 4] [0, 2, 3] ∨
    Covers G 5 f b [0, 1, 4] [2, 3] ∨
    Covers G 5 f b [2, 4] [0, 1, 3] ∨
    Covers G 5 f b [0, 2, 4] [1, 3] ∨
    Covers G 5 f b [1, 2, 4] [0, 3] ∨
    Covers G 5 f b [3, 4] [0, 1, 2] ∨
    Covers G 5 f b [0, 3, 4] [1, 2] ∨
    Covers G 5 f b [1, 3, 4] [0, 2] ∨
    Covers G 5 f b [2, 3, 4] [0, 1] := by
  have sides (P : Fin 6 → Prop) (hp : ∀ x, x ≠ 5 → P x → Wheel5 5 x)
      (hex : ∃ x y : Fin 6, x ≠ 5 ∧ y ≠ 5 ∧ x ≠ y ∧ P x ∧ P y) :
      (P 0 ∧ P 1) ∨ (P 0 ∧ P 2) ∨ (P 0 ∧ P 3) ∨
      (P 0 ∧ P 4) ∨ (P 1 ∧ P 2) ∨ (P 1 ∧ P 3) ∨
      (P 1 ∧ P 4) ∨ (P 2 ∧ P 3) ∨ (P 2 ∧ P 4) ∨
      (P 3 ∧ P 4) := by
    obtain ⟨x, y, hx, hy, hxy, px, py⟩ := hex
    have near : ∀ z, Wheel5 5 z → z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4 := by decide
    have ax := near x (hp x hx px)
    have ay := near y (hp y hy py)
    clear near hp
    grind
  have left := sides (fun x => G (f 5) (f x)) (fun _ h e => (s.star h).mpr (.inl e)) s.left
  have right := sides (fun x => G b (f x)) (fun _ h e => (s.star h).mpr (.inr e)) s.right
  have h0 := (s.star (x := 0) (by decide)).mp (by decide)
  have h1 := (s.star (x := 1) (by decide)).mp (by decide)
  have h2 := (s.star (x := 2) (by decide)).mp (by decide)
  have h3 := (s.star (x := 3) (by decide)).mp (by decide)
  have h4 := (s.star (x := 4) (by decide)).mp (by decide)
  simp +decide [Covers]
  grind

theorem wheel5hub {f : Fin 6 → V} (s : Split Wheel5 G 5 f b)
    (sym : Undirected G) :
    Minor J G := by
  rcases wheel5hub_cases s with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact s.obstruction sym [0, 1] [2, 3, 4] h
      (shores (some 0) none (some 3) (some 2) (some 4) (some 5)) (some 0) (some 1) (by decide)
  · exact s.obstruction sym [0, 2] [1, 3, 4] h
      (shores (some 2) none (some 0) (some 1) (some 5) (some 3)) none none (by decide)
  · exact s.obstruction sym [1, 2] [0, 3, 4] h
      (shores (some 0) (some 3) (some 5) (some 2) none (some 4)) (some 0) (some 1) (by decide)
  · exact s.obstruction sym [0, 1, 2] [3, 4] h
      (shores (some 0) (some 2) none (some 3) (some 5) (some 1)) (some 0) (some 4) (by decide)
  · exact s.obstruction sym [0, 3] [1, 2, 4] h
      (shores (some 0) none (some 3) (some 4) (some 5) (some 1)) none none (by decide)
  · exact s.obstruction sym [1, 3] [0, 2, 4] h
      (shores (some 2) (some 5) (some 0) (some 1) none (some 3)) none none (by decide)
  · exact s.obstruction sym [0, 1, 3] [2, 4] h
      (shores (some 3) none (some 0) (some 4) (some 5) (some 2)) none none (by decide)
  · exact s.obstruction sym [2, 3] [0, 1, 4] h
      (shores (some 3) none (some 0) (some 1) (some 4) (some 5)) (some 1) (some 2) (by decide)
  · exact s.obstruction sym [0, 2, 3] [1, 4] h
      (shores (some 0) none (some 2) (some 1) (some 5) (some 4)) none none (by decide)
  · exact s.obstruction sym [1, 2, 3] [0, 4] h
      (shores (some 0) (some 3) none (some 4) (some 5) (some 2)) (some 0) (some 1) (by decide)
  · exact s.obstruction sym [0, 4] [1, 2, 3] h
      (shores (some 0) (some 3) (some 5) (some 4) none (some 2)) (some 0) (some 1) (by decide)
  · exact s.obstruction sym [1, 4] [0, 2, 3] h
      (shores (some 0) (some 5) (some 2) (some 1) none (some 4)) none none (by decide)
  · exact s.obstruction sym [0, 1, 4] [2, 3] h
      (shores (some 3) (some 5) (some 0) (some 1) (some 4) none) (some 1) (some 2) (by decide)
  · exact s.obstruction sym [2, 4] [0, 1, 3] h
      (shores (some 3) (some 5) (some 0) (some 4) none (some 2)) none none (by decide)
  · exact s.obstruction sym [0, 2, 4] [1, 3] h
      (shores (some 2) none (some 0) (some 1) (some 5) (some 3)) none none (by decide)
  · exact s.obstruction sym [1, 2, 4] [0, 3] h
      (shores (some 0) (some 5) (some 3) (some 4) none (some 1)) none none (by decide)
  · exact s.obstruction sym [3, 4] [0, 1, 2] h
      (shores (some 0) (some 2) (some 5) (some 3) none (some 1)) (some 0) (some 4) (by decide)
  · exact s.obstruction sym [0, 3, 4] [1, 2] h
      (shores (some 0) (some 3) none (some 2) (some 5) (some 4)) (some 0) (some 1) (by decide)
  · exact s.obstruction sym [1, 3, 4] [0, 2] h
      (shores (some 2) (some 5) (some 0) (some 1) none (some 3)) none none (by decide)
  · exact s.obstruction sym [2, 3, 4] [0, 1] h
      (shores (some 0) (some 5) (some 3) (some 2) (some 4) none) (some 0) (some 1) (by decide)

private theorem wheel4hub_cases {f : Fin 5 → V} (s : Split Wheel4 G 4 f b) :
    Assignment G 4 f b [0, 1, 2, 3] [0, 1] [2, 3] ∨
    Covers G 4 f b [0, 2] [1, 3] ∨
    Assignment G 4 f b [0, 1, 2, 3] [1, 2] [0, 3] ∨
    Assignment G 4 f b [0, 1, 2, 3] [0, 3] [1, 2] ∨
    Covers G 4 f b [1, 3] [0, 2] ∨
    Assignment G 4 f b [0, 1, 2, 3] [2, 3] [0, 1] ∨
    Covers G 4 f b [0, 1] [0, 2, 3] ∨
    Covers G 4 f b [0, 1] [1, 2, 3] ∨
    Covers G 4 f b [1, 2] [0, 1, 3] ∨
    Covers G 4 f b [1, 2] [0, 2, 3] ∨
    Covers G 4 f b [0, 1, 2] [0, 3] ∨
    Covers G 4 f b [0, 1, 2] [2, 3] ∨
    Covers G 4 f b [0, 3] [0, 1, 2] ∨
    Covers G 4 f b [0, 3] [1, 2, 3] ∨
    Covers G 4 f b [0, 1, 3] [1, 2] ∨
    Covers G 4 f b [0, 1, 3] [2, 3] ∨
    Covers G 4 f b [2, 3] [0, 1, 2] ∨
    Covers G 4 f b [2, 3] [0, 1, 3] ∨
    Covers G 4 f b [0, 2, 3] [0, 1] ∨
    Covers G 4 f b [0, 2, 3] [1, 2] ∨
    Covers G 4 f b [1, 2, 3] [0, 1] ∨
    Covers G 4 f b [1, 2, 3] [0, 3] := by
  have sides (P : Fin 5 → Prop) (hp : ∀ x, x ≠ 4 → P x → Wheel4 4 x)
      (hex : ∃ x y : Fin 5, x ≠ 4 ∧ y ≠ 4 ∧ x ≠ y ∧ P x ∧ P y) :
      (P 0 ∧ P 1) ∨ (P 0 ∧ P 2) ∨ (P 0 ∧ P 3) ∨
      (P 1 ∧ P 2) ∨ (P 1 ∧ P 3) ∨ (P 2 ∧ P 3) := by
    obtain ⟨x, y, hx, hy, hxy, px, py⟩ := hex
    have near : ∀ z, Wheel4 4 z → z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 := by decide
    have ax := near x (hp x hx px)
    have ay := near y (hp y hy py)
    clear near hp
    grind
  have left := sides (fun x => G (f 4) (f x)) (fun _ h e => (s.star h).mpr (.inl e)) s.left
  have right := sides (fun x => G b (f x)) (fun _ h e => (s.star h).mpr (.inr e)) s.right
  have h0 := (s.star (x := 0) (by decide)).mp (by decide)
  have h1 := (s.star (x := 1) (by decide)).mp (by decide)
  have h2 := (s.star (x := 2) (by decide)).mp (by decide)
  have h3 := (s.star (x := 3) (by decide)).mp (by decide)
  simp +decide [Covers, Assignment]
  grind (splits := 60)

theorem wheel4hub {f : Fin 5 → V} (s : Split Wheel4 G 4 f b)
    (sym : Undirected G) (loop : Loopless G) :
    Minor J G ∨ (∃ g, VertexIso Prism G g) := by
  rcases wheel4hub_cases s with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · right
    exact s.identify sym loop [0, 1] [2, 3] (s.complete sym loop h (by decide))
      (List.get [some 0, some 1, some 4, some 3, some 2, none]) (by decide)
  · left
    exact s.obstruction sym [0, 2] [1, 3] h
      (shores (some 2) none (some 0) (some 3) (some 4) (some 1)) none none (by decide)
  · right
    exact s.identify sym loop [1, 2] [0, 3] (s.complete sym loop h (by decide))
      (List.get [some 0, some 3, none, some 1, some 2, some 4]) (by decide)
  · right
    exact s.identify sym loop [0, 3] [1, 2] (s.complete sym loop h (by decide))
      (List.get [some 0, some 3, some 4, some 1, some 2, none]) (by decide)
  · left
    exact s.obstruction sym [1, 3] [0, 2] h
      (shores (some 2) (some 4) (some 0) (some 3) none (some 1)) none none (by decide)
  · right
    exact s.identify sym loop [2, 3] [0, 1] (s.complete sym loop h (by decide))
      (List.get [some 0, some 1, none, some 3, some 2, some 4]) (by decide)
  · left
    exact s.obstruction sym [0, 1] [0, 2, 3] h
      (shores (some 0) (some 2) (some 4) (some 1) none (some 3)) none none (by decide)
  · left
    exact s.obstruction sym [0, 1] [1, 2, 3] h
      (shores (some 0) none (some 2) (some 1) (some 3) (some 4)) none none (by decide)
  · left
    exact s.obstruction sym [1, 2] [0, 1, 3] h
      (shores (some 2) none (some 0) (some 1) (some 3) (some 4)) none none (by decide)
  · left
    exact s.obstruction sym [1, 2] [0, 2, 3] h
      (shores (some 0) (some 2) (some 4) (some 1) none (some 3)) none none (by decide)
  · left
    exact s.obstruction sym [0, 1, 2] [0, 3] h
      (shores (some 0) (some 2) none (some 3) (some 4) (some 1)) none none (by decide)
  · left
    exact s.obstruction sym [0, 1, 2] [2, 3] h
      (shores (some 0) (some 2) none (some 3) (some 4) (some 1)) none none (by decide)
  · left
    exact s.obstruction sym [0, 3] [0, 1, 2] h
      (shores (some 0) (some 2) (some 4) (some 3) none (some 1)) none none (by decide)
  · left
    exact s.obstruction sym [0, 3] [1, 2, 3] h
      (shores (some 0) none (some 2) (some 1) (some 3) (some 4)) none none (by decide)
  · left
    exact s.obstruction sym [0, 1, 3] [1, 2] h
      (shores (some 2) (some 4) (some 0) (some 1) (some 3) none) none none (by decide)
  · left
    exact s.obstruction sym [0, 1, 3] [2, 3] h
      (shores (some 2) (some 4) (some 0) (some 1) (some 3) none) none none (by decide)
  · left
    exact s.obstruction sym [2, 3] [0, 1, 2] h
      (shores (some 0) (some 2) (some 4) (some 3) none (some 1)) none none (by decide)
  · left
    exact s.obstruction sym [2, 3] [0, 1, 3] h
      (shores (some 2) none (some 0) (some 1) (some 3) (some 4)) none none (by decide)
  · left
    exact s.obstruction sym [0, 2, 3] [0, 1] h
      (shores (some 0) (some 2) none (some 1) (some 4) (some 3)) none none (by decide)
  · left
    exact s.obstruction sym [0, 2, 3] [1, 2] h
      (shores (some 0) (some 2) none (some 1) (some 4) (some 3)) none none (by decide)
  · left
    exact s.obstruction sym [1, 2, 3] [0, 1] h
      (shores (some 0) (some 4) (some 2) (some 1) (some 3) none) none none (by decide)
  · left
    exact s.obstruction sym [1, 2, 3] [0, 3] h
      (shores (some 0) (some 4) (some 2) (some 1) (some 3) none) none none (by decide)

end K33e.Split
