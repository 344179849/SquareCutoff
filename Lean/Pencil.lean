import Mathlib.Analysis.Complex.Polynomial
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Tactic.LinearCombination

namespace Square4.Pencil
structure M where
  a : ℂ
  b : ℂ
  c : ℂ
  d : ℂ

def det (x : M) := x.a*x.d-x.b*x.c
def mix (t : ℂ) (x y : M) : M :=
  ⟨t*x.a+y.a,t*x.b+y.b,t*x.c+y.c,t*x.d+y.d⟩
def zero : M := ⟨0,0,0,0⟩
def outer (u v w s : ℂ) : M := ⟨u*w,u*s,v*w,v*s⟩

theorem factor {x : M} (h : det x=0) :
    ∃ u v w s, x=outer u v w s := by
  rcases x with ⟨a,b,c,d⟩
  change a*d-b*c=0 at h
  by_cases ha : a=0
  · subst a
    simp only [zero_mul, zero_sub, neg_eq_zero, mul_eq_zero] at h
    rcases h with rfl | rfl
    · exact ⟨0,1,c,d,by simp [outer]⟩
    · exact ⟨b,d,0,1,by simp [outer]⟩
  · refine ⟨a,c,1,b/a,?_⟩
    have hd : c*(b/a)=d := by field_simp; linear_combination -h
    simp [outer,ha,hd]
    field_simp

theorem affine_root {x y : M} (hx : det x ≠ 0) : ∃ t, det (mix t x y)=0 := by
  let B := x.a*y.d+y.a*x.d-x.b*y.c-y.b*x.c
  obtain ⟨t,ht⟩ := exists_quadratic_eq_zero (a := det x) (b := B) (c := det y) hx
    (IsAlgClosed.exists_eq_mul_self _)
  refine ⟨t,?_⟩
  dsimp [det,mix,B] at *
  linear_combination ht

-- A two-dimensional linear kernel supplied by its independent spanning pair.
theorem plane_contains_product (P : M → Prop) (x y : M)
    (hx : P x) (mixMem : ∀ t, P (mix t x y))
    (nz : x ≠ zero) (indep : ∀ t, mix t x y ≠ zero) :
    ∃ u v w s, outer u v w s ≠ zero ∧ P (outer u v w s) := by
  by_cases singular : det x=0
  · obtain ⟨u,v,w,s,e⟩ := factor singular
    exact ⟨u,v,w,s,e ▸ nz,e ▸ hx⟩
  · obtain ⟨t,ht⟩ := affine_root (y := y) singular
    obtain ⟨u,v,w,s,e⟩ := factor ht
    exact ⟨u,v,w,s,e ▸ indep t,e ▸ mixMem t⟩

-- A symmetric three-qubit slice is encoded by its four weight amplitudes.
-- P can be the simultaneous kernel of every transformed bond form.
theorem cubic_slice (P : M → Prop) (u v w s : ℂ)
    (nonzero : u≠0 ∨ v≠0 ∨ w≠0 ∨ s≠0)
    (A : P ⟨u,v,v,w⟩) (B : P ⟨v,w,w,s⟩)
    (closed : ∀ x y, P x → P y → ∀ t, P (mix t x y)) :
    ∃ x : M, x ≠ zero ∧ x.b=x.c ∧ det x=0 ∧ P x := by
  by_cases za : (M.mk u v v w) = zero
  · have hu := congrArg M.a za
    have hv := congrArg M.b za
    have hw := congrArg M.d za
    change u=0 at hu
    change v=0 at hv
    change w=0 at hw
    subst u; subst v; subst w
    simp only [ne_eq, not_true_eq_false, false_or] at nonzero
    exact ⟨⟨0,0,0,s⟩,fun e => nonzero (congrArg M.d e),rfl,by simp [det],B⟩
  by_cases sing : det ⟨u,v,v,w⟩ = 0
  · exact ⟨_,za,rfl,sing,A⟩
  obtain ⟨t,ht⟩ := affine_root (y := ⟨v,w,w,s⟩) sing
  refine ⟨mix t ⟨u,v,v,w⟩ ⟨v,w,w,s⟩,?_,rfl,ht,closed _ _ A B t⟩
  intro e
  have e₁ := congrArg M.a e
  have e₂ := congrArg M.b e
  change t*u+v=0 at e₁
  change t*v+w=0 at e₂
  apply sing
  change u*w-v*v=0
  linear_combination u*e₂ - v*e₁

theorem square_factor {x : M} (nz : x≠zero) (symm : x.b=x.c) (sing : det x=0) :
    ∃ k p q : ℂ, k≠0 ∧ (p≠0 ∨ q≠0) ∧ x = outer (k*p) (k*q) p q := by
  rcases x with ⟨a,b,c,d⟩
  change b=c at symm
  subst c
  change a*d-b*b=0 at sing
  by_cases ha : a=0
  · subst a
    have hb : b=0 := by simpa using sing
    subst b
    have hd : d≠0 := fun e => nz (by simp [e,zero])
    exact ⟨d,0,1,hd,Or.inr one_ne_zero,by simp [outer]⟩
  · refine ⟨a,1,b/a,ha,Or.inl one_ne_zero,?_⟩
    have e : a*(b/a)=b := by field_simp
    have f : b*(b/a)=d := by field_simp; linear_combination -sing
    simp [outer,e,f]

-- A nonzero symmetric sixteen-qubit vector has 17 weight amplitudes.
-- Each pair sees the same two-site slices at spectator weights 0 through 14.
theorem weight16 (P : M → Prop) (f : Nat → ℂ)
    (nz : ∃ i, i≤16 ∧ f i≠0)
    (ker : ∀ j, j≤14 → P ⟨f j,f (j+1),f (j+1),f (j+2)⟩)
    (closed : ∀ x y, P x → P y → ∀ t, P (mix t x y)) :
    ∃ k p q : ℂ, k≠0 ∧ (p≠0 ∨ q≠0) ∧ P (outer (k*p) (k*q) p q) := by
  obtain ⟨i,hi,hn⟩ := nz
  let j := min i 13
  have hj : j≤13 := Nat.min_le_right _ _
  have choices : i=j ∨ i=j+1 ∨ i=j+2 ∨ i=j+3 := by dsimp [j]; omega
  have nonzero : f j≠0 ∨ f (j+1)≠0 ∨ f (j+2)≠0 ∨ f (j+3)≠0 := by
    rcases choices with e|e|e|e <;> rw [e] at hn <;> tauto
  obtain ⟨x,hx,hs,hd,hP⟩ := cubic_slice P _ _ _ _ nonzero
    (ker j (by omega)) (ker (j+1) (by omega)) closed
  obtain ⟨k,p,q,hk,hpq,e⟩ := square_factor hx hs hd
  exact ⟨k,p,q,hk,hpq,e ▸ hP⟩

def transpose (x : M) : M := ⟨x.a,x.c,x.b,x.d⟩
def mul (x y : M) : M :=
  ⟨x.a*y.a+x.b*y.c, x.a*y.b+x.b*y.d, x.c*y.a+x.d*y.c, x.c*y.b+x.d*y.d⟩
def nextBasis (m : M) : M := ⟨m.b,m.d,-m.a,-m.c⟩

-- From C = left^T * forbidden choose the basis on the next snake site.
theorem gauge_step (l f : M) (hl : det l≠0) (hf : det f≠0) :
    ∃ r : M, det r≠0 ∧ ∃ k : ℂ, k≠0 ∧
      mul (mul (transpose l) f) r = ⟨0,k,-k,0⟩ := by
  let m := mul (transpose l) f
  have h : det m=det l * det f := by dsimp [m,mul,transpose,det]; ring
  have hn : det m≠0 := h ▸ mul_ne_zero hl hf
  refine ⟨nextBasis m,?_,det m,hn,?_⟩
  · have he : det (nextBasis m)=det m := by dsimp [nextBasis,det]; ring
    exact he ▸ hn
  · change mul m (nextBasis m) = _
    cases m
    simp [mul,nextBasis,det] <;> ring_nf <;> simp

#print axioms gauge_step
#print axioms weight16
#print axioms cubic_slice
#print axioms square_factor
#print axioms factor
#print axioms affine_root
#print axioms plane_contains_product
end Square4.Pencil
