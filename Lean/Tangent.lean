import Coordinates
noncomputable section
namespace Square4.Plane
open PairGrid SnakeBridge RankTwo Distinct Coordinates
open scoped BigOperators

def unitF (col : Bool) : F := Product (basis false) (basis col)

theorem triangular_dead {H Vt : Op} {k : ℂ} (kn : k≠0)
    (form : ∀ u, Null H u → u true false=0 ∧ u true true=k*u false false)
    {n : Nat} (hn : 3≤n) : ¬FF n H Vt := by
  rintro ⟨ψ,nz,h⟩
  obtain ⟨w,⟨x,y,z,live⟩,hs,ht⟩ := RankThree.three_patch hn nz h
  have f (c) := form _ (hs c)
  have g (a) := form _ (ht a)
  have z₀ : w false false false=0 := (mul_eq_zero.mp ((f false).2.symm.trans (g true).1)).resolve_left kn
  have z₁ : w true true true=0 := by rw [(g true).2,(f false).1,mul_zero]
  have z₂ : w false false true=0 := (mul_eq_zero.mp ((f true).2.symm.trans z₁)).resolve_left kn
  have z₃ : w false true true=0 := by rw [(g false).2,z₀,mul_zero]
  cases x <;> cases y <;> cases z <;> first
    | exact live z₀ | exact live z₁ | exact live z₂ | exact live z₃
    | exact live (f _).1 | exact live (g _).1

def entry (j : Bool) (C : F) := if j then -(C true false) else C true true

theorem determinant (j : Bool) (t : ℂ) (C : F) :
    detF (fun x y => t*unitF j x y+C x y)=t*entry j C+detF C := by
  cases j <;> simp [unitF,Product,basis,entry,detF] <;> ring

theorem normalized {H Vt : Op} {j : Bool} {C : F}
    (p : BasisOf (Null H) (unitF j) C) (inv : detF C≠0) (h : FF 4 H Vt) :
    ∀ n, FF n H Vt := by
  by_cases e : entry j C=0
  · cases j
    · have z : C true true=0 := e
      have nd : C false true≠0 := fun k => inv (by simp [detF,z,k])
      let q := C true false/C false true
      have f (u : F) : Null H u ↔ u true true=0 ∧ u true false=q*u false true := by
        rw [p.1]
        constructor
        · rintro ⟨s,t,eq⟩
          simp [eq,unitF,Product,basis,z,q]
          field_simp <;> ring
        · rintro ⟨a,b⟩
          refine ⟨u false false-u false true/C false true*C false false,u false true/C false true,?_⟩
          intro x y; cases x <;> cases y <;> simp [unitF,Product,basis,z,a,b,q] <;> field_simp <;> ring
      obtain ⟨ψ,nz,ker⟩ := h
      exact tangent_cutoff (by decide : 2≤4) f nz ker
    · have z : C true false=0 := neg_eq_zero.mp e
      have nd : C false false≠0 := fun k => inv (by simp [detF,z,k])
      have nd' : C true true≠0 := fun k => inv (by simp [detF,z,k])
      apply False.elim
      apply triangular_dead (H := H) (Vt := Vt) (div_ne_zero nd' nd) _ (by decide : 3≤4) h
      intro u hu
      obtain ⟨s,t,eq⟩ := (p.1 _).mp hu
      constructor
      · simp [eq,unitF,Product,basis,z]
      · simp [eq,unitF,Product,basis]; field_simp <;> ring
  · let t := -(detF C)/entry j C
    let w : V := fun k => if k then 1 else t
    apply sharp_secant.1 H Vt _ h
    refine ⟨unitF j,C,basis false,w,p,?_,?_,?_,C,(p.1 _).mpr ⟨0,1,fun _ _ => by simp⟩,inv⟩
    · simp [Det,basis,w]
    · cases j <;> simp [pencil,detF,unitF,Product,basis]
    · have eq : pencil (unitF j) C w=(fun x y => t*unitF j x y+C x y) := by
        funext x y; simp [pencil,w]
      rw [eq,determinant]; dsimp [t]; field_simp

#print axioms normalized
end Square4.Plane
