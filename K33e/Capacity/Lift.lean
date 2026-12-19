import K33e.Capacity.Product

/-! Embedding a scheduled protocol in a larger space of observations. -/
noncomputable section
namespace K33e.Capacity
open Probability Protocol
open scoped Classical

variable {A B V Ω Ψ : Type} {X : A → Setoid Ω} {Y : B → Setoid Ψ}
  {edge : V → V → Prop} {W : Views V A} {Z : Views V B}

def rename (f : A → B) (e : Send V A ℝ) : Send V B ℝ :=
  ⟨e.sender, e.receiver, f e.label, e.cost⟩

def Keeps (f : A → B) (W : Views V A) (Z : Views V B) :=
  ∀ v a, W v a → Z v (f a)

theorem Keeps.later {f : A → B} (h : Keeps f W Z) (es : List (Send V B ℝ)) :
    Keeps f W (finish Z es) := by
  induction es generalizing Z with
  | nil => exact h
  | cons e es ih => exact ih (fun v a ha => Or.inl (h v a ha))

theorem lift_schedule {f : A → B} {π : Ψ → Ω}
    (obs : ∀ a, Y (f a) = (X a).comap π)
    {es : List (Send V A ℝ)} (run : Scheduled X edge W es) (h : Keeps f W Z) :
    Scheduled Y edge Z (es.map (rename f)) ∧
    Keeps f (finish W es) (finish Z (es.map (rename f))) := by
  induction es generalizing W Z with
  | nil => exact ⟨trivial, h⟩
  | cons e es ih =>
    obtain ⟨⟨adj, n, hn, price, send, same⟩, tail⟩ := run
    have incl : Keeps f (receive W e) (receive Z (rename f e)) := by
      rintro v a (ha | ⟨rfl, rfl⟩)
      · exact .inl (h v a ha)
      · exact .inr ⟨rfl, rfl⟩
    have proj : ∀ a b, (view Y (Z e.sender)).r a b →
        (view X (W e.sender)).r (π a) (π b) := by
      intro a b hab t ht
      have rel := hab (f t) (h _ _ ht)
      rw [obs] at rel
      exact rel
    obtain ⟨sched, last⟩ := ih tail incl
    refine ⟨⟨⟨adj, n, hn, price, Quotient.lift (s := view Y (Z e.sender))
      (fun a => send (Quotient.mk _ (π a)))
      (fun a b hab => congrArg send (Quotient.sound (proj a b hab))), ?_⟩, sched⟩, last⟩
    change Y (f e.label) = _
    rw [obs, same]
    rfl

theorem lift_decoder [Fintype Ω] [Fintype Ψ] {f : A → B} {π : Ψ → Ω}
    {D : Law Ω} {E : Law Ψ} {z : V} {x : A} {b ε : ℝ}
    (obs : ∀ a, Y (f a) = (X a).comap π)
    (marginal : ∀ g, E.expect (fun a => g (π a)) = D.expect g)
    (h : Keeps f W Z) (dec : Decoded D X x (W z) b ε) :
    Decoded E Y (f x) (Z z) b ε := by
  obtain ⟨n, hn, price, mass, msg, same, decode, low⟩ := dec
  have proj : ∀ a b, (view Y (Z z)).r a b → (view X (W z)).r (π a) (π b) := by
    intro a b hab t ht
    have rel := hab (f t) (h _ _ ht)
    rw [obs] at rel
    exact rel
  refine ⟨n, hn, price, ?_, msg ∘ π, ?_, Quotient.lift (s := view Y (Z z))
    (fun a => decode (Quotient.mk _ (π a)))
    (fun a b hab => congrArg decode (Quotient.sound (proj a b hab))), ?_⟩
  · intro a
    rw [obs, ← mass (π a)]
    exact marginal (fun b => if (X x).r (π a) b then 1 else 0)
  · rw [obs, same]
    rfl
  · have err (good : Ω → Prop) : E.error (fun a => good (π a)) = D.error good :=
      marginal (fun a => if good a then 0 else 1)
    exact (err (fun a => decode (Quotient.mk _ a) = msg a)).le.trans low

abbrev ids (I : Type) [Fintype I] : List I := Finset.univ.toList

variable {I J : Type} [Fintype I] [Fintype J]

def labels (f : I → A) (g : J → B) : I ⊕ J → A ⊕ B :=
  Sum.elim (Sum.inl ∘ f) (Sum.inr ∘ g)

def seeds (u : List A) (v : List B) : List (A ⊕ B) :=
  u.map Sum.inl ++ v.map Sum.inr

theorem inputs (f : I → A) (g : J → B) (u : List A) (v : List B)
    (h : ((ids I).map f ++ u).Nodup) (k : ((ids J).map g ++ v).Nodup) :
    let zs := (ids (I ⊕ J)).map (labels f g) ++ seeds u v
    zs.Nodup ∧ (∀ a, Sum.inl a ∈ zs ↔ a ∈ (ids I).map f ++ u) ∧
      (∀ b, Sum.inr b ∈ zs ↔ b ∈ (ids J).map g ++ v) := by
  have nd {L M : Type} (l : List L) (r : List M) (hl : l.Nodup) (hr : r.Nodup) :
      (l.map Sum.inl ++ r.map Sum.inr : List (L ⊕ M)).Nodup := by
    refine (hl.map Sum.inl_injective).append (hr.map Sum.inr_injective) ?_
    simp [List.disjoint_left]
  have perm : (ids (I ⊕ J)).Perm ((ids I).map Sum.inl ++ (ids J).map Sum.inr) := by
    apply (List.perm_ext_iff_of_nodup (Finset.nodup_toList _)
      (nd _ _ (Finset.nodup_toList _) (Finset.nodup_toList _))).mpr
    rintro (i|j) <;> simp
  have eq := (perm.map (labels f g)).append_right (seeds u v)
  simp only [List.map_append, List.map_map, labels, Function.comp_def, Sum.elim_inl,
    Sum.elim_inr, seeds] at eq
  dsimp only
  refine ⟨eq.nodup_iff.mpr ?_, fun a => eq.mem_iff.trans ?_, fun b => eq.mem_iff.trans ?_⟩
  · have order := List.Perm.append_right (v.map (Sum.inr : B → A ⊕ B))
        (List.Perm.append_left (((ids I).map f).map Sum.inl)
          (List.perm_append_comm (l₁ := (ids J).map g |>.map Sum.inr) (l₂ := u.map Sum.inl)))
    have full := nd _ _ h k
    simp only [List.map_append, List.map_map, Function.comp_def, List.append_assoc] at order full ⊢
    exact order.nodup_iff.mpr full
  · simp
  · simp

end K33e.Capacity
