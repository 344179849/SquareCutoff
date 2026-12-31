import SnakeRays
noncomputable section
namespace Square4.SnakeBridge
open scoped BigOperators
open PairGrid

def put {I : Type} [DecidableEq I] (σ : I → Bool) (i j : I) (x y : Bool) :=
  Function.update (Function.update σ i x) j y

def residual {I : Type} [DecidableEq I] (ψ : (I → Bool) → ℂ) (f : F) (i j : I)
    (σ : I → Bool) := ∑ x : Bool, ∑ y : Bool, f x y*ψ (put σ i j x y)

def kill {I : Type} [DecidableEq I] (ψ : (I → Bool) → ℂ) (f : F) (i j : I) :=
  ∀ σ r s, star (f r s)*residual ψ f i j σ=0

def GridN (n : Nat) (H Vt : F) (ψ : ((Fin n × Fin n) → Bool) → ℂ) :=
  (∀ i j k : Fin n, k.val=j.val+1 → kill ψ H (i,j) (i,k)) ∧
  (∀ i j k : Fin n, k.val=i.val+1 → kill ψ Vt (i,j) (k,j))

section
variable {nSites : Nat}
private theorem res_basis (ψ : KetN nSites) (f : F) {i j : (Fin nSites)} (ij : i≠j) (σ : (ConfigN nSites)) :
    residual ψ f i j σ=test ψ f i j (fun k => basis (σ k)) := by
  let G : (Fin nSites) → F := fun _ => basis
  have c : ∀ τ, change G ψ τ=ψ τ := ev_basis ψ
  have p : pull G i j f=f := by
    funext a b; cases a <;> cases b <;> simp [G,pull,Fintype.sum_bool,basis]
  simpa only [residual,put,replace,c,p,G] using four_coordinates G ψ f i j ij σ

theorem lift_test (ψ : KetN nSites) (f : F) {i j : (Fin nSites)} (ij : i≠j)
    (h : ∀ σ, residual ψ f i j σ=0) : ∀ t, test ψ f i j t=0 := by
  let z : KetN nSites := fun τ => ψ τ*f (τ i) (τ j)
  let one : V := fun _ => 1
  have eq (t) : ev z (replace t i j one one)=test ψ f i j t := by
    unfold ev test
    apply Finset.sum_congr rfl
    intro τ _
    have split := (Finset.prod_erase_mul Finset.univ (fun k => replace t i j one one k (τ k)) (Finset.mem_univ j)).symm
    rw [split,← Finset.prod_erase_mul (Finset.univ.erase j) _ (Finset.mem_erase.mpr ⟨ij,Finset.mem_univ _⟩)]
    simp only [replace,Function.update_same,Function.update_noteq ij,one,mul_one,z]
    congr 1
    apply Finset.prod_congr rfl
    intro k hk
    rw [Function.update_noteq (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)),Function.update_noteq (Finset.ne_of_mem_erase hk)]
  have loc : PairGrid.Local z i one j one := fun σ =>
    (eq _).trans ((res_basis ψ f ij σ).symm.trans (h σ))
  intro t
  rw [← eq]
  exact liftLocal loc _ (by simp [replace,Function.update_noteq ij]) (by simp [replace])

end

def tensor {I : Type} [Fintype I] (g : I → V) (σ : I → Bool) := ∏ k, g k (σ k)

theorem tensor_kill {I : Type} [Fintype I] [DecidableEq I] {g : I → V} {i j : I}
    (ij : i≠j) {f : F} (h : pair f (g i) (g j)=0) : kill (tensor g) f i j := by
  intro σ r s
  suffices residual (tensor g) f i j σ=0 by rw [this,mul_zero]
  let R := ∏ k ∈ (Finset.univ.erase j).erase i, g k (σ k)
  have fac (x y : Bool) : tensor g (put σ i j x y)=R*g i x*g j y := by
    unfold tensor
    rw [← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ j),
        ← Finset.prod_erase_mul (Finset.univ.erase j) _ (Finset.mem_erase.mpr ⟨ij,Finset.mem_univ _⟩)]
    simp only [put,Function.update_same,Function.update_noteq ij]
    congr 2
    apply Finset.prod_congr rfl
    intro k hk
    rw [Function.update_noteq (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)),Function.update_noteq (Finset.ne_of_mem_erase hk)]
  simp only [residual,fac,Fintype.sum_bool]
  simp only [pair,Fintype.sum_bool] at h
  linear_combination R*h

theorem entangled_cutoff (H Vt : F) (hH : detF H≠0) (hV : detF Vt≠0)
    (ψ : KetN 16) (live : ∃ σ, ψ σ≠0)
    (kernel : ∀ i j, Edge i j → kill ψ (label H Vt i j) i j) :
    ∀ n, ∃ Φ, (∃ σ, Φ σ≠0) ∧ GridN n H Vt Φ := by
  classical
  have input : Allowed H Vt ψ := by
    intro i j e
    apply lift_test _ _ (Fin.ne_of_lt e.1)
    intro σ
    have nonzero : ∃ r s, label H Vt i j r s≠0 := by
      by_contra! z
      have df : detF (label H Vt i j)=0 := by simp [detF,z]
      unfold label at df
      split at df
      · split at df
        · exact hH df
        · exact hH (by simpa [detF,mul_comm] using df)
      · exact hV df
    obtain ⟨r,s,k⟩ := nonzero
    exact (mul_eq_zero.mp (kernel i j e σ r s)).resolve_left (by simpa using k)
  obtain ⟨g,hg⟩ := infinite_product H Vt hH hV ψ input live
  intro n
  let v : (Fin n × Fin n) → V := fun i => g i.1.val i.2.val
  refine ⟨tensor v,?_,?_,?_⟩
  · have nz (i) : NZ (v i) := (hg _ _).1
    exact ⟨fun i => Classical.choose (nz i),Finset.prod_ne_zero_iff.mpr
      (fun i _ => Classical.choose_spec (nz i))⟩
  · intro i j k hk
    apply tensor_kill
    · intro e; have := congrArg (fun p : Fin n × Fin n => p.2.val) e; dsimp at this; omega
    simpa [v,hk] using (hg i.val j.val).2.1
  · intro i j k hk
    apply tensor_kill
    · intro e; have := congrArg (fun p : Fin n × Fin n => p.1.val) e; dsimp at this; omega
    simpa [v,hk] using (hg i.val j.val).2.2

def rc (i : Site) : Fin 4 × Fin 4 := (⟨i.val/4,by omega⟩,
  ⟨col i,by unfold col; split <;> omega⟩)
def idx (p : Fin 4 × Fin 4) := site p.1.val p.2.val
private theorem rc_idx : ∀ p, rc (idx p)=p := by decide
private theorem idx_rc : ∀ i, idx (rc i)=i := by decide

private theorem reindex_kill {ψ : ((Fin 4 × Fin 4) → Bool) → ℂ} {f : F} {i j : Site}
    (h : kill ψ f (rc i) (rc j)) : kill (fun σ => ψ (fun p => σ (idx p))) f i j := by
  intro σ r s
  have eq (x y : Bool) : (fun p => put σ i j x y (idx p))=
      put (fun p => σ (idx p)) (rc i) (rc j) x y := by
    funext p
    have left : idx p=i ↔ p=rc i :=
      ⟨fun e => (rc_idx p).symm.trans (congrArg rc e),fun e => e ▸ idx_rc i⟩
    have right : idx p=j ↔ p=rc j :=
      ⟨fun e => (rc_idx p).symm.trans (congrArg rc e),fun e => e ▸ idx_rc j⟩
    simp [put,Function.update,left,right]
  simpa only [residual,eq] using h (fun p => σ (idx p)) r s

private theorem reverse_kill {I : Type} [DecidableEq I] {ψ : (I → Bool) → ℂ}
    {i j : I} (ne : i≠j) {f : F} (h : kill ψ f j i) : kill ψ (fun x y => f y x) i j := by
  intro σ r s
  have eq (x y : Bool) : put σ i j x y=put σ j i y x := by
    funext k
    by_cases kj : k=j <;> by_cases ki : k=i <;> simp_all [put,Function.update]
  have e := h σ s r
  simpa only [residual,Fintype.sum_bool,eq,add_assoc,add_left_comm,add_comm] using e

def Horizontal (p q : Fin 4 × Fin 4) := p.1=q.1 ∧ q.2.val=p.2.val+1
def Vertical (p q : Fin 4 × Fin 4) := p.2=q.2 ∧ q.1.val=p.1.val+1

theorem two_entangled (H Vt : F) (hH : detF H≠0) (hV : detF Vt≠0)
    {ψ : ((Fin 4 × Fin 4) → Bool) → ℂ} (live : ∃ σ, ψ σ≠0) (kernel : GridN 4 H Vt ψ) :
    ∀ n, ∃ Φ, (∃ σ, Φ σ≠0) ∧ GridN n H Vt Φ := by
  let χ : KetN 16 := fun σ => ψ (fun p => σ (idx p))
  have nz : ∃ τ, χ τ≠0 := by
    obtain ⟨σ,h⟩ := live
    exact ⟨fun i => σ (rc i),by simpa [χ,rc_idx] using h⟩
  have hor {p q} (h : Horizontal p q) : kill ψ H p q := by
    rcases p with ⟨i,j⟩; rcases q with ⟨l,k⟩
    obtain ⟨rfl,hk⟩ := h
    exact kernel.1 _ _ _ hk
  have ver {p q} (h : Vertical p q) : kill ψ Vt p q := by
    rcases p with ⟨i,j⟩; rcases q with ⟨k,l⟩
    obtain ⟨rfl,hk⟩ := h
    exact kernel.2 _ _ _ hk
  apply entangled_cutoff H Vt hH hV χ nz
  intro i j e
  apply reindex_kill
  unfold label
  split
  next same =>
    split
    next even =>
      apply hor
      exact (by unfold Horizontal; decide : ∀ i j : Site, Edge i j → i.val/4=j.val/4 →
          i.val/4%2=0 → Horizontal (rc i) (rc j)) i j e same even
    next odd =>
      apply reverse_kill
      · intro h; exact (Fin.ne_of_lt e.1) ((idx_rc i).symm.trans ((congrArg idx h).trans (idx_rc j)))
      apply hor
      exact (by unfold Horizontal; decide : ∀ i j : Site, Edge i j → i.val/4=j.val/4 →
          i.val/4%2≠0 → Horizontal (rc j) (rc i)) i j e same odd
  next diff =>
    apply ver
    exact (by unfold Vertical; decide : ∀ i j : Site, Edge i j → i.val/4≠j.val/4 →
        Vertical (rc i) (rc j)) i j e diff

#print axioms two_entangled
#print axioms entangled_cutoff
end Square4.SnakeBridge
