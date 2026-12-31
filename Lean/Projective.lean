import Lean
namespace Square4.Projective

def iter {A : Type} (F : A → A) : Nat → A → A
  | 0, x => x
  | n+1, x => F (iter F n x)

theorem tile {A : Type} {H V : A → A} {S : A → Prop} {x : A}
    (hx : S x) (sh : ∀ y, S y → S (H y)) (sv : ∀ y, S y → S (V y))
    (comm : ∀ y, S y → H (V y) = V (H y)) :
    ∃ g : Nat → Nat → A, ∀ i j,
      g i (j+1) = H (g i j) ∧ g (i+1) j = V (g i j) := by
  have vmem : ∀ i, S (iter V i x) := by
    intro i
    induction i with
    | zero => exact hx
    | succ i ih => exact sv _ ih
  have hmem (y) (hy : S y) : ∀ j, S (iter H j y) := by
    intro j
    induction j with
    | zero => exact hy
    | succ j ih => exact sh _ ih
  have slide : ∀ j y, S y → iter H j (V y) = V (iter H j y) := by
    intro j
    induction j with
    | zero => intro y _; rfl
    | succ j ih =>
      intro y hy
      exact (congrArg H (ih y hy)).trans (comm _ (hmem y hy j))
  exact ⟨fun i j => iter H j (iter V i x), fun i j => ⟨rfl, slide j _ (vmem i)⟩⟩

private theorem moving {A : Type} {F G : A → A} {x : A} {S : A → Prop}
    (neq : F x ≠ x) (inj : ∀ u v, F u = F v → u = v)
    (bound : ∀ z, S z → z = x ∨ z = F x)
    (f2 : S (F (F x))) (gx : S (G x)) (g2 : S (G (G x)))
    (comm : F (G x) = G (F x)) :
    (∀ y, y=x ∨ y=F x → F y=x ∨ F y=F x) ∧
    (∀ y, y=x ∨ y=F x → G y=x ∨ G y=F x) := by
  have ff : F (F x) = x := (bound _ f2).resolve_right (fun e => neq (inj _ _ e))
  constructor
  · intro y h
    cases h with
    | inl e => exact Or.inr (congrArg F e)
    | inr e => exact Or.inl ((congrArg F e).trans ff)
  · intro y h
    cases h with
    | inl e => exact e ▸ bound _ gx
    | inr e =>
      cases bound _ gx with
      | inl g => exact Or.inr (((congrArg G e).trans comm.symm).trans (congrArg F g))
      | inr g => have hy : G y = G (G x) := congrArg G (e.trans g.symm)
                 exact (bound _ g2).elim (fun k => Or.inl (hy.trans k)) (fun k => Or.inr (hy.trans k))

theorem two_point_tile {A : Type} {H V : A → A} {x : A} {S : A → Prop}
    (ih : ∀ u v, H u = H v → u = v) (iv : ∀ u v, V u = V v → u = v)
    (two : ∀ a b z, S a → S b → S z → b ≠ a → z=a ∨ z=b)
    (hx : S x) (h1 : S (H x)) (h2 : S (H (H x)))
    (v1 : S (V x)) (v2 : S (V (V x))) (comm : ∀ z, S z → H (V z)=V (H z)) :
    ∃ g : Nat → Nat → A, ∀ i j,
      g i (j+1) = H (g i j) ∧ g (i+1) j = V (g i j) := by
  let _ : DecidableEq A := Classical.typeDecidableEq A
  by_cases h : H x = x
  · by_cases v : V x = x
    · exact ⟨fun _ _ => x, fun _ _ => ⟨h.symm,v.symm⟩⟩
    · have b := fun z hz => two x (V x) z hx v1 hz v
      obtain ⟨sv,sh⟩ := moving v iv b v2 h1 h2 (comm x hx).symm
      apply tile (x := x) (S := fun y => y=x ∨ y=V x) (Or.inl rfl) sh sv
      intro y hy
      exact comm y (hy.elim (fun e => e ▸ hx) (fun e => e ▸ v1))
  · have b := fun z hz => two x (H x) z hx h1 hz h
    obtain ⟨sh,sv⟩ := moving h ih b h2 v1 v2 (comm x hx)
    apply tile (x := x) (S := fun y => y=x ∨ y=H x) (Or.inl rfl) sh sv
    intro y hy
    exact comm y (hy.elim (fun e => e ▸ hx) (fun e => e ▸ h1))

#print axioms tile
#print axioms two_point_tile
end Square4.Projective

