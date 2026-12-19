import K33e.Decomposition.Tracking
import K33e.Graph.Subdivision

/-! Contract all marked edges except the chosen ones. Each unused ear is
assigned to a single endpoint independent of the direction of traversal.
This lets subdivision obstructions be applied even when the other edges of
the obstruction are themselves virtual. -/

namespace K33e.Tracked
variable {U V : Type} {G : Graph V} {H M : Graph U} {f : U → V}
    {D : U → U → V → Prop}

private noncomputable def owner (i j : U) :=
  Classical.choose (show ∃ x : U, x = i ∨ x = j from ⟨i,.inl rfl⟩)

private theorem owns (i j : U) : owner i j = i ∨ owner i j = j :=
  Classical.choose_spec (show ∃ x : U, x = i ∨ x = j from ⟨i,.inl rfl⟩)

private theorem owner_swap (i j : U) : owner i j = owner j i := by
  have eq : (fun x => x = i ∨ x = j) = (fun x => x = j ∨ x = i) :=
    funext fun _ => propext or_comm
  exact (show ∀ (p q : U → Prop) (h : ∃ x, p x) (k : ∃ x, q x),
    p = q → Classical.choose h = Classical.choose k from
    fun p q _ _ e => by subst q; rfl) _ _ _ _ eq

/-- K marks the pairs whose internal vertices must remain available. -/
def cluster (f : U → V) (D : U → U → V → Prop) (M K : Graph U) (i : U) (z : V) :=
  z = f i ∨ ∃ x y, M x y ∧ ¬K x y ∧ owner x y = i ∧ D x y z

variable (r : Tracked G H M f D)
    {K : Graph U} {a b i j : U} {x y : V}
include r

theorem unique (p : cluster f D M K i x) (q : cluster f D M K j x) : i = j := by
  rcases p with p | ⟨s,t,m,_,rfl,h⟩ <;> rcases q with q | ⟨u,v,n,_,rfl,k⟩
  · exact r.inj (p.symm.trans q)
  · subst x; exact False.elim (r.privateSet n k)
  · subst x; exact False.elim (r.privateSet m h)
  · rcases r.apart m n h k with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · rfl
    · exact owner_swap _ _

theorem excludes (m : M a b) (ka : K a b) (kb : K b a) (d : D a b x)
    (p : cluster f D M K i x) : False := by
  rcases p with rfl|⟨u,v,n,no,_,k⟩
  · exact r.privateSet m d
  · rcases r.apart m n d k with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact no ka
    · exact no kb

theorem access (p : cluster f D M K i x) :
    Walk G (cluster f D M K i) (f i) x := by
  rcases p with rfl|⟨u,v,m,no,e,h⟩
  · exact .stay (.inl rfl)
  have take : ∀ z, D u v z → cluster f D M K i z :=
    fun z d => .inr ⟨u,v,m,no,e,d⟩
  have ear := r.ear m
  have start : ∃ z, D u v z ∧ G (f i) z := by
    rcases owns u v with o|o
    · rw [← e,o]; exact ear.left
    · rw [← e,o]; exact ear.right
  obtain ⟨z,d,g⟩ := start
  exact .join (.hop (.inl rfl) (take _ d) g) ((ear.connected d h).weaken take)

theorem linked (sym : Undirected G) (i : U) : Linked G (cluster f D M K i) :=
  fun _ _ p q => .join ((r.access p).reverse sym) (r.access q)

theorem adjacent (sym : Undirected G) (e : H i j) (no : ¬K i j) :
    ∃ x y, cluster f D M K i x ∧ cluster f D M K j y ∧ G x y := by
  by_cases m : M i j
  · rcases owns i j with h|h
    · obtain ⟨z,d,g⟩ := (r.ear m).right
      exact ⟨z,f j,.inr ⟨i,j,m,no,h,d⟩,.inl rfl,sym g⟩
    · obtain ⟨z,d,g⟩ := (r.ear m).left
      exact ⟨f i,z,.inl rfl,.inr ⟨i,j,m,no,h,d⟩,g⟩
  · exact ⟨f i,f j,.inl rfl,.inl rfl,r.direct e m⟩

theorem subdivided (sym : Undirected G) (m : M a b) : Minor (subdivide H a b) G := by
  let K := fun i j => SamePair i j a b
  let B : Option U → V → Prop
    | none => D a b
    | some i => cluster f D M K i
  have ear := r.ear m
  have apart : ∀ ⦃i z⦄, D a b z → cluster f D M K i z → False :=
    fun _ _ => r.excludes m (.inl ⟨rfl,rfl⟩) (.inr ⟨rfl,rfl⟩)
  have touch : ∀ i, i = a ∨ i = b → ∃ z, D a b z ∧ G (f i) z := by
    rintro _ (rfl|rfl)
    · exact ear.left
    · exact ear.right
  refine ⟨B,?_,?_,?_,?_⟩
  · rintro (_|i)
    · obtain ⟨z,h,_⟩ := ear.left; exact ⟨z,h⟩
    · exact ⟨_,.inl rfl⟩
  · rintro (_|i) (_|j) z h k
    · rfl
    · exact False.elim (apart h k)
    · exact False.elim (apart k h)
    · exact congrArg some (r.unique h k)
  · rintro (_|i) x y h k
    · exact ear.connected h k
    · exact r.linked sym i h k
  · rintro (_|i) (_|j) e
    · exact False.elim e
    · obtain ⟨z,d,g⟩ := touch j e
      exact ⟨z,f j,d,.inl rfl,sym g⟩
    · obtain ⟨z,d,g⟩ := touch i e
      exact ⟨f i,z,.inl rfl,d,g⟩
    · exact r.adjacent (K := K) sym e.1 e.2

end K33e.Tracked
