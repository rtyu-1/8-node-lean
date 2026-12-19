import K33e.Graph.ClassifySmall
import K33e.Graph.WheelHub
import K33e.Graph.WheelRim

/-!
# Classification of finite simple 3-connected graphs excluding K₃,₃−e

This uses edge contraction, including the case when the endpoints have
common neighbours. No splitter theorem or catalogue of seeds is assumed.
-/

namespace K33e

universe u
variable {U V : Type u} {H : Graph U} {G : Graph V}

theorem Split.classify {i : U} {f : U → V} {b : V} (s : Split H G i f b)
    (und : Undirected H) (simpleH : Loopless H) (prior : Classified H)
    (large : ¬ AtMost V 4) (sym : Undirected G) (simple : Loopless G)
    (free : JFree G) : Classified G := by
  by_cases wheel : IsWheel H
  · obtain ⟨h, k, r, w⟩ := wheel
    rcases w.cover i with rfl | ⟨m, lt, eq⟩
    · have prism := (s.hub w und simpleH sym simple).resolve_left free
      exact .inr (.inr (.inr (.inr (.inl prism))))
    · obtain ⟨t, wt, start⟩ := w.rotate m lt
      have e := start.trans eq
      rw [← e] at s
      exact .inr (.inr (.inr (.inr (.inr (s.rim wt und sym simple free)))))
  · exact s.classifyNonWheel prior wheel large sym simple free

/-- The deletion-based notion of three-connectivity permits small graphs.
Those on at most three vertices form the first clause of Classified. -/
theorem classifyThreeConnected (finite : Enumerated V)
    (sym : Undirected G) (simple : Loopless G) (tri : ThreeConnected G)
    (free : JFree G) : Classified G := by
  apply splitInduction Classified _ _ finite sym simple tri free
  · intro _ _ small und loop tr _
    exact classifySmall small und loop tr
  · intro _ _ _ _ _ _ _ s _ und loop _ _ prior large _ sy lp _ fr
    exact s.classify und loop prior large sy lp fr

end K33e
