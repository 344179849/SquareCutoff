import RankDispatch
noncomputable section
namespace Square4.Implication
open PairGrid SnakeBridge RankTwo Distinct Ranks Coordinates
open scoped BigOperators

def Z {I : Type} [DecidableEq I] (ψ : (I → Bool) → ℂ) (i j : I) (f : F) :=
  ∀ σ, SnakeBridge.residual ψ f i j σ=0

def rev (f : F) : F := fun i j => f j i
def induced (f g : F) : F := fun a c => f a false*g true c-f a true*g false c

theorem reverse {I : Type} [DecidableEq I] {ψ : (I → Bool) → ℂ} {i j : I} (ne : i≠j)
    {f : F} (z : Z ψ i j f) : Z ψ j i (rev f) := by
  intro σ
  have eq (x y) : put σ j i x y=put σ i j y x := by
    funext k; by_cases a : k=i <;> by_cases b : k=j <;> simp_all [put,Function.update]
  simpa only [SnakeBridge.residual,Fintype.sum_bool,rev,eq,add_assoc,add_left_comm,add_comm] using z σ

theorem add {I : Type} [DecidableEq I] {ψ : (I → Bool) → ℂ} {i j : I}
    {f g : F} (h : Z ψ i j f) (k : Z ψ i j g) : Z ψ i j (fun x y => f x y+g x y) := by
  intro σ; have a := h σ; have b := k σ
  simp only [SnakeBridge.residual,Fintype.sum_bool] at *; linear_combination a+b

theorem chain {I : Type} [DecidableEq I] {ψ : (I → Bool) → ℂ} {i j k : I}
    (ij : i≠j) (ik : i≠k) (jk : j≠k) {f g : F} (e : Z ψ i j f) (v : Z ψ j k g) :
    Z ψ i k (induced f g) := by
  intro σ
  let τ := fun a b c => Function.update (put σ i j a b) k c
  have first (c) : (∑ a : Bool, ∑ b : Bool, f a b*ψ (τ a b c))=0 := by
    have rule (a b : Bool) : put (Function.update σ k c) i j a b=τ a b c := by
      funext t; by_cases l : t=i <;> by_cases r : t=j <;> by_cases u : t=k <;>
        simp [τ,put,Function.update,l,r,u,ij,ik,jk,Ne.symm ij,Ne.symm ik,Ne.symm jk]
    simpa only [SnakeBridge.residual,rule] using e (Function.update σ k c)
  have last (a) : (∑ b : Bool, ∑ c : Bool, g b c*ψ (τ a b c))=0 := v (Function.update σ i a)
  have untouched (a c) : put σ i k a c=τ a (σ j) c := by
    funext t; by_cases l : t=i <;> by_cases r : t=j <;> by_cases u : t=k <;>
      simp_all [τ,put,Function.update]
  simp only [SnakeBridge.residual,untouched,induced,Fintype.sum_bool] at *
  cases σ j
  · linear_combination g true false*first false+g true true*first true -
      f false true*last false-f true true*last true
  · linear_combination -g false false*first false-g false true*first true+
      f false false*last false+f true false*last true

def squareForm (J : F) (a b : V) : F := fun x y => Product a b x y+
  induced (induced J (Product a b)) (rev J) x y

theorem square {I : Type} [DecidableEq I] {ψ : (I → Bool) → ℂ} {p q u v : I}
    (pq : p≠q) (pu : p≠u) (pv : p≠v) (qv : q≠v) (uv : u≠v)
    {J : F} {a b : V} (top : Z ψ p q J) (bottom : Z ψ u v J)
    (right : Z ψ q v (Product a b)) (left : Z ψ p u (Product a b)) :
    Z ψ p u (squareForm J a b) :=
  add left (chain pv pu (Ne.symm uv) (chain pq pv qv top right) (reverse uv bottom))

theorem det_square (J : F) (a b : V) :
    detF (squareForm J a b)= -(pair J (perp a) (perp a)*pair J (perp b) (perp b)) := by
  simp only [detF,squareForm,induced,rev,Product,pair,perp,Fintype.sum_bool]; ring

#print axioms square
#print axioms det_square
end Square4.Implication
