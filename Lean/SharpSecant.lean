import TwoRoots
noncomputable section
namespace Square4.Distinct
open RankTwo PairGrid SnakeBridge
open scoped BigOperators

def FF (n : Nat) (H Vt : Op) := ∃ ψ, (∃ σ, ψ σ≠0) ∧ Grid n H Vt ψ
def Secant (H : Op) := ∃ A B : F, ∃ z w : V, BasisOf (Null H) A B ∧
  Det z w≠0 ∧ detF (pencil A B z)=0 ∧ detF (pencil A B w)=0 ∧ ∃ t, Null H t ∧ detF t≠0
def TestSize (d : Nat) := ∀ H Vt : Op, Secant H → FF d H Vt → ∀ n, FF n H Vt

private def leftF (i : Bool) := basis i
private def rightF (i : Bool) : V := if i then fun _ => 1 else basis true
private def g₀ : F := fun x y => basis false x * basis false y
private def g₁ : F := fun x y => basis true x * (basis false y - basis true y)
private def anti : F := fun x y => basis false x*basis true y-basis true x*basis false y
def exampleH : Op := fun r s x y => g₀ r s*g₀ x y+g₁ r s*g₁ x y
def exampleV : Op := fun r s x y => anti r s*anti x y

theorem example_entries :
    ∀ A ∈ [exampleH,exampleV], ∀ r s x y, A r s x y=0 ∨ A r s x y=1 ∨ A r s x y= -1 := by
  intro A h r s x y
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl <;> cases r <;> cases s <;> cases x <;> cases y <;>
    norm_num [exampleH,exampleV,g₀,g₁,anti,basis]

private theorem hker (u : F) :
    Null exampleH u ↔ u false false=0 ∧ u true false=u true true := by
  constructor
  · intro h
    have a := h false false
    have b := h true false
    simp [exampleH,Fintype.sum_bool,g₀,g₁,basis] at a b
    exact ⟨a,by linear_combination b⟩
  · rintro ⟨a,b⟩ r s
    cases r <;> cases s <;> simp [exampleH,Fintype.sum_bool,g₀,g₁,basis,a,b]

private theorem exPlane : Plane exampleH leftF rightF := by
  constructor
  · intro u; rw [hker]
    constructor
    · rintro ⟨a,b⟩
      refine ⟨u false true,u true false,?_⟩
      intro x y; cases x <;> cases y <;> simp [Product,leftF,rightF,basis,a,b]
    · rintro ⟨s,t,e⟩
      simp [e,Product,leftF,rightF,basis]
  · intro s t h
    have f := h false true
    have g := h true false
    simpa [Product,leftF,rightF,basis] using And.intro f g

private theorem example_secant : Secant exampleH := by
  let A := Product (leftF false) (rightF false)
  let B := Product (leftF true) (rightF true)
  refine ⟨A,B,basis false,basis true,exPlane,?_,?_,?_,(fun x y => A x y+B x y),?_,?_⟩
  · simp [Det,basis]
  · simp [pencil,A,B,detF,Product,leftF,rightF,basis]
  · simp [pencil,A,B,detF,Product,leftF,rightF,basis]
  · apply (exPlane.1 _).mpr
    exact ⟨1,1,fun i j => by simp [A,B]⟩
  · simp [A,B,detF,Product,leftF,rightF,basis]

theorem example_fails : ¬FF 4 exampleH exampleV := by
  rintro ⟨ψ,nz,h⟩
  obtain ⟨k,v,_⟩ := cutoff_with_mode exPlane
    (by simp [D,Det,leftF,basis]) (by simp [D,Det,rightF,basis]) nz h
  have e := (hker _).mp v
  cases k <;> simp [Product,rightF,leftF,basis] at e

private def colVec (j : Nat) : V := if j=0 then basis false else if j=1 then basis true else fun _ => 1

theorem example_passes (n : Nat) (hn : n≤3) : FF n exampleH exampleV := by
  classical
  let v : (Fin n × Fin n) → V := fun p => colVec p.2.val
  refine ⟨tensor v,?_,?_,?_⟩
  · have nz (p) : NZ (v p) := by
      by_cases z : p.2.val=0
      · exact ⟨false,by simp [v,colVec,z,basis]⟩
      · exact ⟨true,by simp [v,colVec,z,basis]; split <;> simp [basis]⟩
    exact ⟨fun p => Classical.choose (nz p),Finset.prod_ne_zero_iff.mpr
      (fun p _ => Classical.choose_spec (nz p))⟩
  · intro i j k hk
    apply productK
    · intro e; have := congrArg (fun p : Fin n × Fin n => p.2.val) e; dsimp at this; omega
    apply (hker _).mpr
    have two : j.val=0 ∨ j.val=1 := by omega
    rcases two with z|z <;> simp [Product,v,colVec,hk,z,basis]
  · intro i j k hk
    apply productK
    · intro e; have := congrArg (fun p : Fin n × Fin n => p.1.val) e; dsimp at this; omega
    intro r s
    cases r <;> cases s <;> simp [Fintype.sum_bool,exampleV,anti,basis,Product,v,mul_comm]

theorem sharp_secant : IsLeast {d : Nat | TestSize d} 4 := by
  constructor
  · intro H Vt ⟨A,B,z,w,p,zw,r₁,r₂,reg⟩ ⟨ψ,nz,h⟩
    exact two_roots p zw r₁ r₂ reg nz h
  · intro d hd
    by_contra! small
    exact example_fails (hd exampleH exampleV example_secant (example_passes d (by omega)) 4)

#print axioms sharp_secant
open scoped ComplexConjugate
/-- Every complex expectation is a nonnegative real number. -/
def Positive (H : Op) := ∀ u : F, ∃ t : ℝ, 0≤t ∧
  (∑ r : Bool, ∑ s : Bool, ∑ x : Bool, ∑ y : Bool, conj (u r s)*H r s x y*u x y)=(t : ℂ)

theorem example_positive : Positive exampleH ∧ Positive exampleV := by
  constructor
  · intro u
    refine ⟨Complex.normSq (u false false)+Complex.normSq (u true false-u true true),
      add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _),?_⟩
    rw [Complex.ofReal_add, ← Complex.mul_conj, ← Complex.mul_conj]
    simp only [Fintype.sum_bool, exampleH, g₀, g₁, basis, map_sub]
    norm_num <;> ring
  · intro u
    refine ⟨Complex.normSq (u false true-u true false),Complex.normSq_nonneg _,?_⟩
    rw [← Complex.mul_conj]
    simp only [Fintype.sum_bool, exampleV, anti, basis, map_sub]
    norm_num <;> ring

def PositiveTestSize (d : Nat) := ∀ H Vt : Op, Positive H → Positive Vt →
  Secant H → FF d H Vt → ∀ n, FF n H Vt

theorem sharp_positive_secant : IsLeast {d : Nat | PositiveTestSize d} 4 := by
  constructor
  · intro H Vt _ _; exact sharp_secant.1 H Vt
  · intro d hd
    by_contra! small
    exact example_fails (hd exampleH exampleV example_positive.1 example_positive.2
      example_secant (example_passes d (by omega)) 4)

#print axioms sharp_positive_secant
end Square4.Distinct
