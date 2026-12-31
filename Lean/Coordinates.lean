import Axes
noncomputable section
namespace Square4.Coordinates
open PairGrid RankTwo Distinct SnakeBridge
open scoped BigOperators

/-- Rows of B are the new single-qubit basis vectors in old coordinates. -/
def inBasis (B : F) (A : Op) : Op := fun r s x y => pair (A r s) (B x) (B y)
def expand (B : F) (u : F) : F := fun a b =>
  ∑ x : Bool, ∑ y : Bool, u x y*B x a*B y b

theorem null_expand (B : F) (A : Op) (u : F) :
    Null (inBasis B A) u ↔ Null A (expand B u) := by
  have e (r s : Bool) : (∑ x : Bool, ∑ y : Bool, inBasis B A r s x y*u x y)=
      ∑ x : Bool, ∑ y : Bool, A r s x y*expand B u x y := by
    simp only [Fintype.sum_bool,inBasis,expand,pair]; ring
  simp only [Null,e]

def rename {I J : Type} (e : I ≃ J) (ψ : (I → Bool) → ℂ) :=
  fun σ : J → Bool => ψ (fun i => σ (e i))

theorem renameK {I J : Type} [DecidableEq I] [DecidableEq J] (e : I ≃ J)
    {A : Op} {ψ : (I → Bool) → ℂ} {i j : I} (h : K A ψ i j) :
    K A (rename e ψ) (e i) (e j) := by
  intro σ
  have rule (x y : Bool) : (fun k => put σ (e i) (e j) x y (e k))=
      put (fun k => σ (e k)) i j x y := by
    funext k; simp [put,Function.update]
  change Null A (fun x y => ψ (fun k => put σ (e i) (e j) x y (e k)))
  simp_rw [rule]; exact h _

theorem changedK {N : Nat} (B : F) {A : Op} {ψ : KetN N} {i j : Fin N} (ij : i≠j)
    (h : K A ψ i j) : K (inBasis B A) (change (fun _ => dual B) ψ) i j := by
  let G : Fin N → F := fun _ => dual B
  intro σ r s
  let f := inBasis B A r s
  have back (a b : Bool) : pull G i j f a b=D B*D B*A r s a b := by
    cases a <;> cases b <;> simp only [G,f,inBasis,pair,pull,dual,adj,D,Det,Fintype.sum_bool] <;> ring
  have ff (τ : ConfigN N) : SnakeBridge.residual ψ (pull G i j f) i j τ=0 := by
    have z := h τ r s
    simp only [SnakeBridge.residual,back,Slice,Fintype.sum_bool] at *
    linear_combination D B*D B*z
  exact (four_coordinates G ψ f i j ij σ).trans (lift_test ψ _ ij ff _)

theorem ff_forward {n : Nat} (B : F) (inv : D B≠0) {H Vt : Op} (h : FF n H Vt) :
    FF n (inBasis B H) (inBasis B Vt) := by
  classical
  obtain ⟨ψ,⟨σ,nz⟩,h⟩ := h
  let I := Fin n × Fin n
  let e := Fintype.equivFin I
  let χ := rename e ψ
  let η := change (fun _ => dual B) χ
  have live : ∃ τ, χ τ≠0 := ⟨fun k => σ (e.symm k),by simpa [χ,rename] using nz⟩
  have d : Det (dual B false) (dual B true)≠0 := by
    convert inv using 1; simp [dual,adj,D,Det]; ring
  obtain ⟨τ,ne⟩ := change_nonzero (fun _ => dual B) (fun _ => d) χ live
  refine ⟨rename e.symm η,⟨fun p => τ (e p),by simpa [rename,η] using ne⟩,?_,?_⟩
  · intro i j k hk
    have pq : (i,j)≠(i,k) := by intro v; have := congrArg (fun p : I => p.2.val) v; dsimp at this; omega
    simpa using renameK e.symm (changedK B (e.injective.ne pq) (renameK e (h.1 i j k hk)))
  · intro i j k hk
    have pq : (i,j)≠(k,j) := by intro v; have := congrArg (fun p : I => p.1.val) v; dsimp at this; omega
    simpa using renameK e.symm (changedK B (e.injective.ne pq) (renameK e (h.2 i j k hk)))

theorem expand_undo (B u : F) (a b : Bool) :
    expand B (expand (adj B) u) a b=D B^2*u a b := by
  cases a <;> cases b <;> simp only [expand,Fintype.sum_bool,adj,D,Det] <;> ring

theorem ff_basis {n : Nat} (B : F) (inv : D B≠0) (H Vt : Op) :
    FF n H Vt ↔ FF n (inBasis B H) (inBasis B Vt) := by
  refine ⟨ff_forward B inv,?_⟩
  intro old
  have d : D (adj B)≠0 := by convert inv using 1; simp [adj,D,Det]; ring
  obtain ⟨ψ,nz,h⟩ := ff_forward (adj B) d old
  have undo (A : Op) (u : F) (q : Null (inBasis (adj B) (inBasis B A)) u) : Null A u := by
    have t := (null_expand _ _ _).mp ((null_expand _ _ _).mp q)
    intro r s
    have eq := t r s
    simp only [expand_undo,Fintype.sum_bool] at eq
    apply (mul_eq_zero.mp (show D B^2*_=0 from ?_)).resolve_left (pow_ne_zero _ inv)
    simp only [Fintype.sum_bool]; linear_combination eq
  exact ⟨ψ,nz,fun i j k hk σ => undo _ _ (h.1 i j k hk σ),fun i j k hk σ => undo _ _ (h.2 i j k hk σ)⟩

#print axioms ff_basis
end Square4.Coordinates
