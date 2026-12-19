import K33e.Graph.SplitCertificate

/-! SplitK4. Each list of neighbours is checked against the two
split-degree conditions and the old star. The remaining finite checks
are evaluated by Lean's kernel. -/

namespace K33e.Split

universe u
variable {V : Type u} {G : Graph V} {b : V}

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000

private theorem k4zero_cases {f : Fin 4 → V} (s : Split K4 G 0 f b) :
    Assignment G 0 f b [1, 2, 3] [1, 2] [1, 3] ∨
    Assignment G 0 f b [1, 2, 3] [1, 2] [2, 3] ∨
    Assignment G 0 f b [1, 2, 3] [1, 3] [1, 2] ∨
    Assignment G 0 f b [1, 2, 3] [1, 3] [2, 3] ∨
    Assignment G 0 f b [1, 2, 3] [2, 3] [1, 2] ∨
    Assignment G 0 f b [1, 2, 3] [2, 3] [1, 3] ∨
    Assignment G 0 f b [1, 2, 3] [1, 2] [1, 2, 3] ∨
    Assignment G 0 f b [1, 2, 3] [1, 3] [1, 2, 3] ∨
    Assignment G 0 f b [1, 2, 3] [2, 3] [1, 2, 3] ∨
    Assignment G 0 f b [1, 2, 3] [1, 2, 3] [1, 2] ∨
    Assignment G 0 f b [1, 2, 3] [1, 2, 3] [1, 3] ∨
    Assignment G 0 f b [1, 2, 3] [1, 2, 3] [2, 3] ∨
    Assignment G 0 f b [1, 2, 3] [1, 2, 3] [1, 2, 3] := by
  have sides (P : Fin 4 → Prop) (hp : ∀ x, x ≠ 0 → P x → K4 0 x)
      (hex : ∃ x y : Fin 4, x ≠ 0 ∧ y ≠ 0 ∧ x ≠ y ∧ P x ∧ P y) :
      (P 1 ∧ P 2) ∨ (P 1 ∧ P 3) ∨ (P 2 ∧ P 3) := by
    obtain ⟨x, y, hx, hy, hxy, px, py⟩ := hex
    have near : ∀ z, K4 0 z → z = 1 ∨ z = 2 ∨ z = 3 := by decide
    have ax := near x (hp x hx px)
    have ay := near y (hp y hy py)
    clear near hp
    grind
  have left := sides (fun x => G (f 0) (f x)) (fun _ h e => (s.star h).mpr (.inl e)) s.left
  have right := sides (fun x => G b (f x)) (fun _ h e => (s.star h).mpr (.inr e)) s.right
  have h1 := (s.star (x := 1) (by decide)).mp (by decide)
  have h2 := (s.star (x := 2) (by decide)).mp (by decide)
  have h3 := (s.star (x := 3) (by decide)).mp (by decide)
  simp +decide [Assignment]
  grind (splits := 60)

theorem k4zero {f : Fin 4 → V} (s : Split K4 G 0 f b)
    (sym : Undirected G) (loop : Loopless G) :
    (∃ g, VertexIso Wheel4 G g) ∨ (∃ g, VertexIso K5e G g) ∨ (∃ g, VertexIso K5 G g) := by
  rcases k4zero_cases s with h | h | h | h | h | h | h | h | h | h | h | h | h
  · left
    exact s.identify sym loop [1, 2] [1, 3] (s.complete sym loop h (by decide))
      (List.get [some 0, some 2, some 3, none, some 1]) (by decide)
  · left
    exact s.identify sym loop [1, 2] [2, 3] (s.complete sym loop h (by decide))
      (List.get [some 0, some 1, some 3, none, some 2]) (by decide)
  · left
    exact s.identify sym loop [1, 3] [1, 2] (s.complete sym loop h (by decide))
      (List.get [some 0, some 3, some 2, none, some 1]) (by decide)
  · left
    exact s.identify sym loop [1, 3] [2, 3] (s.complete sym loop h (by decide))
      (List.get [some 0, some 1, some 2, none, some 3]) (by decide)
  · left
    exact s.identify sym loop [2, 3] [1, 2] (s.complete sym loop h (by decide))
      (List.get [some 0, some 3, some 1, none, some 2]) (by decide)
  · left
    exact s.identify sym loop [2, 3] [1, 3] (s.complete sym loop h (by decide))
      (List.get [some 0, some 2, some 1, none, some 3]) (by decide)
  · right
    left
    exact s.identify sym loop [1, 2] [1, 2, 3] (s.complete sym loop h (by decide))
      (List.get [some 1, some 2, none, some 0, some 3]) (by decide)
  · right
    left
    exact s.identify sym loop [1, 3] [1, 2, 3] (s.complete sym loop h (by decide))
      (List.get [some 1, some 3, none, some 0, some 2]) (by decide)
  · right
    left
    exact s.identify sym loop [2, 3] [1, 2, 3] (s.complete sym loop h (by decide))
      (List.get [some 2, some 3, none, some 0, some 1]) (by decide)
  · right
    left
    exact s.identify sym loop [1, 2, 3] [1, 2] (s.complete sym loop h (by decide))
      (List.get [some 0, some 1, some 2, some 3, none]) (by decide)
  · right
    left
    exact s.identify sym loop [1, 2, 3] [1, 3] (s.complete sym loop h (by decide))
      (List.get [some 0, some 1, some 3, some 2, none]) (by decide)
  · right
    left
    exact s.identify sym loop [1, 2, 3] [2, 3] (s.complete sym loop h (by decide))
      (List.get [some 0, some 2, some 3, some 1, none]) (by decide)
  · right
    right
    exact s.identify sym loop [1, 2, 3] [1, 2, 3] (s.complete sym loop h (by decide))
      (List.get [some 0, some 1, some 2, some 3, none]) (by decide)

theorem k4 {i : Fin 4} {f : Fin 4 → V} (s : Split K4 G i f b)
    (sym : Undirected G) (loop : Loopless G) :
    (∃ g, VertexIso Wheel4 G g) ∨ (∃ g, VertexIso K5e G g) ∨ (∃ g, VertexIso K5 G g) := by
  have all : ∀ x : Fin 4, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by decide
  rcases all i with rfl | rfl | rfl | rfl
  · exact k4zero s sym loop
  · exact k4zero (s.relabel 0 (List.get [1, 0, 2, 3]) rfl (by decide)) sym loop
  · exact k4zero (s.relabel 0 (List.get [2, 0, 1, 3]) rfl (by decide)) sym loop
  · exact k4zero (s.relabel 0 (List.get [3, 0, 1, 2]) rfl (by decide)) sym loop

end K33e.Split
