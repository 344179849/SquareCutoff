import Lower

namespace Square4
-- The four output coordinates of |00><00| + (|10>-|11>)(<10|-<11|).
def bond {K : Type} [Sub K] (z : K) (u : Bool → Bool → K) : Bool → Bool → K
  | false, false => u false false
  | false, true => z
  | true, false => u true false - u true true
  | true, true => u true true - u true false

def killed {K : Type} [Sub K] (z : K) (u : Bool → Bool → K) :=
  ∀ i j, bond z u i j = z

theorem bond_kernel {K : Type} [Sub K] {z : K}
    (subZero : ∀ x y : K, x-y=z ↔ x=y) (u : Bool → Bool → K) :
    killed z u ↔ Edge z u := by
  constructor
  · intro h
    exact ⟨h false false, (subZero _ _).mp (h true false)⟩
  · intro h i j
    cases i <;> cases j
    · exact h.1
    · rfl
    · exact (subZero _ _).mpr h.2
    · exact (subZero _ _).mpr h.2.symm

theorem operator_kernel {K E : Type} [Sub K] {z : K}
    (subZero : ∀ x y : K, x-y=z ↔ x=y) (ψ : E → Amp K)
    (h₁ : ∀ e c d, killed z (fun a b => ψ e a b c d))
    (h₂ : ∀ e a d, killed z (fun b c => ψ e a b c d))
    (h₃ : ∀ e a b, killed z (fun c d => ψ e a b c d)) :
    ∀ e a b c d, ψ e a b c d = z := by
  apply square_kernel
  intro e
  exact ⟨fun c d => (bond_kernel subZero _).mp (h₁ e c d),
         fun a d => (bond_kernel subZero _).mp (h₂ e a d),
         fun a b => (bond_kernel subZero _).mp (h₃ e a b)⟩

#print axioms bond_kernel
#print axioms operator_kernel
end Square4

