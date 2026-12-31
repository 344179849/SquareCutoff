import Certificate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.Complex.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Block
noncomputable section
namespace Square4.Certificate
open scoped BigOperators
open Matrix

def selectRow (i : Fin 16) : Fin 24 := ⟨([0,2,4,6,12,14,18,22,3,9,13,15,19,5,7,11] : List Nat).get! i.val % 24, Nat.mod_lt _ (by decide)⟩
def selectCol (i : Fin 16) : Fin 16 := ⟨([0,1,2,3,8,9,4,12,13,6,14,15,7,10,11,5] : List Nat).get! i.val % 16, Nat.mod_lt _ (by decide)⟩
private def returnCol (i : Fin 16) : Fin 16 := ⟨([0,1,2,3,6,15,9,12,4,5,13,14,7,8,10,11] : List Nat).get! i.val % 16, Nat.mod_lt _ (by decide)⟩
def reorder : Fin 16 ≃ Fin 16 := ⟨selectCol,returnCol,by decide,by decide⟩
def integerMatrix : Matrix (Fin 24) (Fin 16) ℤ := fun i j => coeff i.val j.val
def minor : Matrix (Fin 16) (Fin 16) ℤ := fun i j => integerMatrix (selectRow i) (reorder j)
set_option maxRecDepth 32768 in
theorem triangular : ∀ i j : Fin 16, i<j → minor i j=0 := by decide
theorem diagonal : ∀ i : Fin 16, minor i i=1 ∨ minor i i= -1 := by decide

theorem lift_minor {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℤ)
    (h : ((Int.castRingHom (ZMod 2)).mapMatrix A).det≠0) : ((Int.castRingHom ℂ).mapMatrix A).det≠0 := by
  have nz : A.det≠0 := by
    intro z; apply h
    exact ((Int.castRingHom (ZMod 2)).map_det A).symm.trans (by rw [z,map_zero])
  intro z
  have e := ((Int.castRingHom ℂ).map_det A).trans z
  change (A.det : ℂ)=0 at e
  exact nz (Int.cast_eq_zero.mp e)

def castRect {m n : Type} (K : Type) [Field K] (A : Matrix m n ℤ) : Matrix m n K :=
  fun i j => (A i j : K)

attribute [local irreducible] Matrix.det

private theorem injective_submatrix {K m n : Type} [Field K] [Fintype n] [DecidableEq n]
    (A : Matrix m n K) (r : n → m) (p : n ≃ n) (d : (A.submatrix r p).det≠0) :
    Function.Injective A.mulVec := by
  let S := A.submatrix r p
  have inv : IsUnit S := (Matrix.isUnit_iff_isUnit_det S).mpr (isUnit_iff_ne_zero.mpr d)
  have inj : Function.Injective S.mulVec := (Matrix.mulVec_injective_iff_isUnit (A := S)).mpr inv
  have sub (v : n → K) (i : n) : S.mulVec (fun j => v (p j)) i=A.mulVec v (r i) :=
    p.sum_comp (fun j => A (r i) j*v j)
  intro x y eq
  have e : (fun j => x (p j))=(fun j => y (p j)) := inj (funext fun i =>
    (sub x i).trans ((congrFun eq (r i)).trans (sub y i).symm))
  funext j; simpa using congrFun e (p.symm j)

theorem triangular_lift {m n : Nat}
    (A : Matrix (Fin m) (Fin n) ℤ) (r : Fin n → Fin m) (p : Fin n ≃ Fin n)
    (tri : ∀ i j, i<j → A (r i) (p j)=0) (diag : ∀ i, A (r i) (p i)=1 ∨ A (r i) (p i)= -1) :
    Function.Injective (castRect (ZMod 2) A).mulVec ∧ Function.Injective (castRect ℂ A).mulVec := by
  let B := A.submatrix r p
  let S := (Int.castRingHom (ZMod 2)).mapMatrix B
  have low : S.BlockTriangular OrderDual.toDual := by
    intro i j h; change (Int.castRingHom (ZMod 2)) (A (r i) (p j))=0; rw [tri i j h,map_zero]
  have good : S.det≠0 := by
    rw [Matrix.det_of_lowerTriangular _ low]
    apply Finset.prod_ne_zero_iff.mpr; intro i _
    change (Int.castRingHom (ZMod 2)) (A (r i) (p i))≠0
    rcases diag i with z|z <;> rw [z] <;> simp
  have conclude (K : Type) [Field K] (d : ((Int.castRingHom K).mapMatrix B).det≠0) :
      Function.Injective (castRect K A).mulVec := by
    have eq : (castRect K A).submatrix r p=(Int.castRingHom K).mapMatrix B := rfl
    apply injective_submatrix (castRect K A) r p
    rw [eq]; exact d
  exact ⟨conclude (ZMod 2) good,conclude ℂ (lift_minor B good)⟩

theorem both_injective : Function.Injective (castRect (ZMod 2) integerMatrix).mulVec ∧
    Function.Injective (castRect ℂ integerMatrix).mulVec :=
  triangular_lift integerMatrix selectRow reorder triangular diagonal

private theorem rank_eq_width {K : Type} [Field K] {m n : Nat}
    (A : Matrix (Fin m) (Fin n) K) (inj : Function.Injective A.mulVec) :
    FiniteDimensional.finrank K (LinearMap.range A.mulVecLin)=n := by
  exact (LinearMap.finrank_range_of_inj (f := A.mulVecLin) inj).trans
    (by simp [FiniteDimensional.finrank_pi])

theorem mod2_full_rank :
    FiniteDimensional.finrank (ZMod 2) (LinearMap.range (castRect (ZMod 2) integerMatrix).mulVecLin)=16 :=
  rank_eq_width (castRect (ZMod 2) integerMatrix) both_injective.1

theorem complex_null {v : Fin 16 → ℂ} (h : (castRect ℂ integerMatrix).mulVec v=0) : v=0 :=
  both_injective.2 (h.trans (Matrix.mulVec_zero _).symm)

#print axioms mod2_full_rank
#print axioms lift_minor
#print axioms complex_null
end Square4.Certificate
