import Implication
noncomputable section
namespace Square4.Low
open PairGrid SnakeBridge RankTwo Distinct Ranks Coordinates Implication
open scoped BigOperators

def one (f : F) : Op := fun _ _ => f
theorem one_iff (f u : F) : Null (one f) u ↔ evaluate f u=0 :=
  ⟨fun h => h false false,fun h _ _ => h⟩
theorem ff_one {n : Nat} {A B : Op} {f g : F} (a : Single A f) (b : Single B g) :
    FF n A B ↔ FF n (one f) (one g) := by
  have h₁ (u) := (a u).trans (one_iff f u).symm
  have h₂ (u) := (b u).trans (one_iff g u).symm
  constructor
  · rintro ⟨ψ,nz,h⟩; exact ⟨ψ,nz,fun i j k e σ => (h₁ _).mp (h.1 i j k e σ),
      fun i j k e σ => (h₂ _).mp (h.2 i j k e σ)⟩
  · rintro ⟨ψ,nz,h⟩; exact ⟨ψ,nz,fun i j k e σ => (h₁ _).mpr (h.1 i j k e σ),
      fun i j k e σ => (h₂ _).mpr (h.2 i j k e σ)⟩

theorem pure_grid {H Vt : Op} (g : Nat → Nat → V) (live : ∀ i j, NZ (g i j))
    (hor : ∀ i j, Null H (Product (g i j) (g i (j+1))))
    (ver : ∀ i j, Null Vt (Product (g i j) (g (i+1) j))) (n : Nat) : FF n H Vt := by
  classical
  let v : (Fin n × Fin n) → V := fun p => g p.1.val p.2.val
  refine ⟨tensor v,⟨fun p => Classical.choose (live p.1.val p.2.val),Finset.prod_ne_zero_iff.mpr
    (fun p _ => Classical.choose_spec (live p.1.val p.2.val))⟩,?_,?_⟩
  · intro i j k hk; apply productK
    · intro e; have := congrArg (fun p : Fin n × Fin n => p.2.val) e; dsimp at this; omega
    simpa [v,hk] using hor i.val j.val
  · intro i j k hk; apply productK
    · intro e; have := congrArg (fun p : Fin n × Fin n => p.1.val) e; dsimp at this; omega
    simpa [v,hk] using ver i.val j.val

theorem one_pair (H : F) (x y : V) : Null (one H) (Product x y) ↔ pair H x y=0 := by
  rw [one_iff]; simp only [evaluate,Product,pair,mul_assoc]

theorem uniform (H Vt : F) {v : V} (nz : NZ v) (a : pair H v v=0) (b : pair Vt v v=0) :
    ∀ n, FF n (one H) (one Vt) := pure_grid (fun _ _ => v) (fun _ _ => nz)
      (fun _ _ => (one_pair _ _ _).mpr a) (fun _ _ => (one_pair _ _ _).mpr b)

theorem quad (H : F) : ∃ v, NZ v ∧ pair H v v=0 := by
  by_cases h : H true true=0
  · exact ⟨basis true,⟨true,by simp [basis]⟩,by simp [pair,Fintype.sum_bool,basis,h]⟩
  · obtain ⟨t,ht⟩ := exists_quadratic_eq_zero (a := H true true) (b := H false true+H true false)
      (c := H false false) h (IsAlgClosed.exists_eq_mul_self _)
    refine ⟨fun i => if i then t else 1,⟨false,one_ne_zero⟩,?_⟩
    simp [pair,Fintype.sum_bool]; linear_combination ht

theorem snake_input {H Vt : F} (h : FF 4 (one H) (one Vt)) :
    ∃ ψ : KetN 16, (∃ σ, ψ σ≠0) ∧ ∀ i j, Edge i j → Z ψ i j (label H Vt i j) := by
  obtain ⟨ψ,⟨σ,nz⟩,h⟩ := h
  let e : (Fin 4 × Fin 4) ≃ Site := ⟨idx,rc,by decide,by decide⟩
  let χ := rename e ψ
  refine ⟨χ,⟨fun i => σ (e.symm i),by simpa [χ,rename] using nz⟩,?_⟩
  have transport {f : F} {i j : Site} (c : K (one f) ψ (rc i) (rc j)) : Z χ i j f := by
    have z := renameK e (i := e.symm i) (j := e.symm j) c
    simp only [Equiv.apply_symm_apply] at z; exact fun τ => z τ false false
  have hor {i j : Site} (eq : Horizontal (rc i) (rc j)) : Z χ i j H := by
    apply transport
    generalize ep : rc i=p at eq ⊢
    generalize eq' : rc j=q at eq ⊢
    obtain ⟨r,c⟩ := p; obtain ⟨s,d⟩ := q
    unfold Horizontal at eq
    obtain ⟨rfl,hk⟩ := eq
    exact h.1 _ _ _ hk
  have ver {i j : Site} (eq : Vertical (rc i) (rc j)) : Z χ i j Vt := by
    apply transport
    generalize ep : rc i=p at eq ⊢
    generalize eq' : rc j=q at eq ⊢
    obtain ⟨r,c⟩ := p; obtain ⟨s,d⟩ := q
    unfold Vertical at eq
    obtain ⟨rfl,hk⟩ := eq
    exact h.2 _ _ _ hk
  intro i j edge
  unfold label; split
  next same =>
    split
    next even => exact hor ((by unfold Horizontal; decide : ∀ i j : Site, Edge i j → i.val/4=j.val/4 →
      i.val/4%2=0 → Horizontal (rc i) (rc j)) i j edge same even)
    next odd => exact reverse (Fin.ne_of_gt edge.1) (hor
      ((by unfold Horizontal; decide : ∀ i j : Site, Edge i j → i.val/4=j.val/4 →
      i.val/4%2≠0 → Horizontal (rc j) (rc i)) i j edge same odd))
  next diff => exact ver ((by unfold Vertical; decide : ∀ i j : Site, Edge i j → i.val/4≠j.val/4 →
    Vertical (rc i) (rc j)) i j edge diff)

theorem factor_pair (a b u v : V) : pair (Product a b) u v=dot a u*dot b v := by
  simp only [pair,dot,Product,Fintype.sum_bool]; ring
theorem perp_dot (a : V) : dot a (perp a)=0 := by simp [dot,perp,Fintype.sum_bool]; ring
theorem perp_nz {a : V} (h : NZ a) : NZ (perp a) := by
  obtain ⟨i,e⟩ := h; cases i
  · exact ⟨true,by simpa [perp] using e⟩
  · exact ⟨false,e⟩

#print axioms snake_input
end Square4.Low
