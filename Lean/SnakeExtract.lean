import SnakeWeights

noncomputable section
namespace Square4.SnakeBridge
open PairGrid
open scoped BigOperators

def adj (f : F) : F
  | false,false => f true true
  | false,true => -f false true
  | true,false => -f true false
  | true,true => f false false

def transformed (l r f : F) (x y : Bool) :=
  ∑ a : Bool, ∑ b : Bool, f a b*adj l a x*adj r b y

def applyF (l : F) (u : V) (a : Bool) := ∑ b : Bool, l a b*u b
def pair (f : F) (u v : V) := ∑ a : Bool, ∑ b : Bool, f a b*u a*v b
def readM (m : Pencil.M) : F
  | false,false => m.a
  | false,true => m.b
  | true,false => m.c
  | true,true => m.d

private theorem undo (G : Site → F) (i j : Site) (f : F) (a b : Bool) :
    pull G i j (transformed (G i) (G j) f) a b = (detF (G i)*detF (G j))*f a b := by
  cases a <;> cases b <;> simp only [pull,transformed,Fintype.sum_bool,adj,detF] <;> ring

private theorem adj_live (f : F) (inv : detF f≠0) (p q : ℂ) (nz : p≠0 ∨ q≠0) :
    NZ (applyF (adj f) (fun b => if b then q else p)) := by
  by_contra! bad
  have h : ∀ k, applyF (adj f) (fun b => if b then q else p) k=0 := by
    simpa [NZ] using bad
  have e := h false
  have d := h true
  simp [applyF,adj,Fintype.sum_bool] at e d
  have hp : detF f * p=0 := by unfold detF; linear_combination f false false*e+f false true*d
  have hq : detF f * q=0 := by unfold detF; linear_combination f true false*e+f true true*d
  exact nz.elim (fun h => h ((mul_eq_zero.mp hp).resolve_left inv))
    (fun h => h ((mul_eq_zero.mp hq).resolve_left inv))

theorem product_of_symmetry (H Vt : F) (ψ : KetN 16) (hψ : Allowed H Vt ψ)
    (G : Site → F) (inv : ∀ i, detF (G i)≠0) (live : ∃ σ, change G ψ σ≠0)
    (swap : ∀ i : Site, i.val<15 → ∀ σ,
      change G ψ (replace σ i (i+1) false true)=change G ψ (replace σ i (i+1) true false)) :
    ∃ v : Site → V, (∀ i, NZ (v i)) ∧
       ∀ i j, Edge i j → pair (label H Vt i j) (v i) (v j)=0 := by
  obtain ⟨f,hf⟩ := weights (change G ψ) swap
  let T := fun i j => transformed (G i) (G j) (label H Vt i j)
  let P := fun m : Pencil.M => ∀ i j, Edge i j →
     (∑ x : Bool, ∑ y : Bool, T i j x y * readM m x y)=0
  obtain ⟨σ,hσ⟩ := live
  have fnz : ∃ n, n≤16 ∧ f n≠0 := by
    refine ⟨wt σ,?_,(hf σ) ▸ hσ⟩
    simpa [wt] using List.count_le_length true (List.ofFn σ)
  have ker (n : Nat) (hn : n≤14) :
      P ⟨f n,f (n+1),f (n+1),f (n+2)⟩ := by
    intro i j e
    let τ := spectator i j ⟨n,by omega⟩
    have old := four_coordinates G ψ (T i j) i j (Fin.ne_of_lt e.1) τ
    have eq : test ψ (pull G i j (T i j)) i j (fun k => G k (τ k))=0 := by
      calc
        _ = (detF (G i)*detF (G j))*test ψ (label H Vt i j) i j (fun k => G k (τ k)) := by
          unfold test; rw [Finset.mul_sum]; apply Finset.sum_congr rfl
          intro ξ _; dsimp [T]; rw [undo]; ring
        _ = 0 := by rw [hψ i j e,mul_zero]
    have hw (x y : Bool) : wt (replace τ i j x y)=n+bitN x+bitN y :=
      spectator_weight i j e ⟨n,by omega⟩ x y
    have z := old.trans eq
    simp_rw [hf,hw] at z
    simpa [Fintype.sum_bool,bitN,readM] using z
  have closed : ∀ m n, P m → P n → ∀ t, P (Pencil.mix t m n) := by
    intro m n hm hn t i j e
    have h₁ := hm i j e
    have h₂ := hn i j e
    simp only [Fintype.sum_bool,readM,Pencil.mix] at *
    linear_combination t*h₁+h₂
  obtain ⟨k,p,q,hk,hpq,ok⟩ := Pencil.weight16 P f fnz ker closed
  let u : V := fun b => if b then q else p
  refine ⟨fun i => applyF (adj (G i)) u,fun i => adj_live _ (inv i) p q hpq,?_⟩
  intro i j e
  have h := ok i j e
  apply (mul_eq_zero.mp (show k*pair _ _ _=0 from ?_)).resolve_left hk
  simp only [T,transformed,Fintype.sum_bool,Pencil.outer,readM] at h
  simp only [pair,applyF,Fintype.sum_bool,u,Bool.false_eq_true,if_false,if_true]
  linear_combination h

theorem actual_product (H Vt : F) (hH : detF H≠0) (hV : detF Vt≠0)
    (ψ : KetN 16) (hψ : Allowed H Vt ψ) (nz : ∃ σ, ψ σ≠0) :
    ∃ v : Site → V, (∀ i, NZ (v i)) ∧
       ∀ i j, Edge i j → pair (label H Vt i j) (v i) (v j)=0 := by
  obtain ⟨G,inv,live,swap⟩ := actual_path H Vt hH hV ψ hψ nz
  exact product_of_symmetry H Vt ψ hψ G inv live swap

#print axioms actual_product
end Square4.SnakeBridge
