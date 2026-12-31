import Lean
namespace Square4.Mixed

def parity : Nat → Bool
  | 0 => false
  | n+1 => !(parity n)

private theorem force {A : Type} {H : A → A} {a b : A}
    (na : H a ≠ a) (nb : H b ≠ b) {x y : A}
    (edge : H x = a ∨ H y = b) :
    (x=a → H y=b) ∧ (y=b → H x=a) := by
  constructor
  · intro e
    exact edge.resolve_left (fun f => na ((congrArg H e).symm.trans f))
  · intro e
    exact edge.resolve_right (fun f => nb ((congrArg H e).symm.trans f))

private theorem pair {A : Type} {H : A → A} {a b x y : A}
    (inj : ∀ u v, H u=H v → u=v) (na : H a ≠ a) (nb : H b ≠ b)
    (e₀ : x=a ∨ y=b) (e₁ : H x=a ∨ H y=b)
    (e₂ : H (H x)=a ∨ H (H y)=b)
    (e₃ : H (H (H x))=a ∨ H (H (H y))=b) :
    H (H a)=a ∧ H (H b)=b ∧ ((x=a ∧ y=H b) ∨ (x=H a ∧ y=b)) := by
  obtain ⟨l₁,r₁⟩ := force na nb e₁
  obtain ⟨l₂,r₂⟩ := force na nb e₂
  obtain ⟨l₃,r₃⟩ := force na nb e₃
  cases e₀ with
  | inl hx =>
    have hy := l₁ hx
    have hxx := r₂ hy
    have hyyy := l₃ hxx
    have pa := (congrArg (fun z => H (H z)) hx).symm.trans hxx
    have pb := (congrArg (fun z => H (H z)) hy).symm.trans hyyy
    exact ⟨pa,pb,Or.inl ⟨hx,inj _ _ (hy.trans pb.symm)⟩⟩
  | inr hy =>
    have hx := r₁ hy
    have hyy := l₂ hx
    have hxxx := r₃ hyy
    have pa := (congrArg (fun z => H (H z)) hx).symm.trans hxxx
    have pb := (congrArg (fun z => H (H z)) hy).symm.trans hyy
    exact ⟨pa,pb,Or.inr ⟨inj _ _ (hx.trans pa.symm),hy⟩⟩

theorem extension {A : Type} {H : A → A} {a b : A}
    (inj : ∀ u v, H u=H v → u=v) (u : Nat → Nat → A)
    (h : ∀ i j, i<3 → j<3 → u i (j+1)=H (u i j))
    (v : ∀ i j, i<2 → j<4 → u i j=a ∨ u (i+1) j=b) :
    ∃ g : Nat → Nat → A, ∀ i j, g i (j+1)=H (g i j) ∧
      (g i j=a ∨ g (i+1) j=b) := by
  let _ : DecidableEq A := Classical.typeDecidableEq A
  by_cases na : H a=a
  · exact ⟨fun _ _ => a, fun _ _ => ⟨na.symm,Or.inl rfl⟩⟩
  by_cases nb : H b=b
  · exact ⟨fun _ _ => b, fun _ _ => ⟨nb.symm,Or.inr rfl⟩⟩
  have rows (i : Nat) (hi : i<2) : H (H a)=a ∧ H (H b)=b ∧ ((u i 0=a ∧ u (i+1) 0=H b) ∨ (u i 0=H a ∧ u (i+1) 0=b)) := by
    have e₁ := v i 1 hi (by decide)
    have e₂ := v i 2 hi (by decide)
    have e₃ := v i 3 hi (by decide)
    rw [h i 0 (by omega) (by decide), h (i+1) 0 (by omega) (by decide)] at e₁
    rw [h i 1 (by omega) (by decide), h (i+1) 1 (by omega) (by decide), h i 0 (by omega) (by decide), h (i+1) 0 (by omega) (by decide)] at e₂
    rw [h i 2 (by omega) (by decide), h (i+1) 2 (by omega) (by decide), h i 1 (by omega) (by decide), h (i+1) 1 (by omega) (by decide), h i 0 (by omega) (by decide), h (i+1) 0 (by omega) (by decide)] at e₃
    exact pair inj na nb (v i 0 hi (by decide)) e₁ e₂ e₃
  obtain ⟨pa,pb,p⟩ := rows 0 (by decide)
  obtain ⟨_,_,q⟩ := rows 1 (by decide)
  have orbit : b=a ∨ b=H a := by
    cases p with
    | inl p =>
      cases q with
      | inl q => exact Or.inr (pb.symm.trans (congrArg H (p.2.symm.trans q.1)))
      | inr q => exact Or.inl (inj _ _ (p.2.symm.trans q.1))
    | inr p =>
      cases q with
      | inl q => exact Or.inl (p.2.symm.trans q.1)
      | inr q => exact Or.inr (p.2.symm.trans q.1)
  cases orbit with
  | inl e =>
    subst b
    refine ⟨fun i j => Bool.rec (H a) a (parity i == parity j), ?_⟩
    intro i j
    simp only [parity]
    cases parity i <;> cases parity j <;> simp [pa]
  | inr e =>
    subst b
    refine ⟨fun _ j => Bool.rec a (H a) (parity j), ?_⟩
    intro i j
    simp only [parity]
    cases parity j <;> simp [pa]

#print axioms extension
end Square4.Mixed
