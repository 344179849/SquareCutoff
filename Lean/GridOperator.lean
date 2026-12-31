import Operator
import Grid3

namespace Square4.Grid3

def slice {K : Type} (ψ : Nat → K) (x p q : Nat) : Bool → Bool → K
  | false,false => ψ x
  | true,false => ψ (x+2^p)
  | false,true => ψ (x+2^q)
  | true,true => ψ (x+2^p+2^q)

-- Twice the antisymmetric projector, so normalization is unnecessary.
def antisym {K : Type} [Sub K] (z : K) (u : Bool → Bool → K) : Bool → Bool → K
  | false,false | true,true => z
  | false,true => u false true - u true false
  | true,false => u true false - u false true

theorem nonzero_common_kernel {K : Type} [Sub K] (z one : K) (hne : one ≠ z)
    (subZero : ∀ x y : K, x-y=z ↔ x=y) :
    ∃ ψ : Nat → K, ψ 146 ≠ z ∧
      (∀ (x : Fin 512) p, p ∈ [0,1,3,4,6,7] → base x p (p+1) = true →
        killed z (slice ψ x p (p+1))) ∧
      (∀ (x : Fin 512) p, p ∈ [0,1,2,3,4,5] → base x p (p+3) = true →
        ∀ i j, antisym z (slice ψ x p (p+3)) i j = z) := by
  refine ⟨amp z one, witness_nonzero hne, ?_, ?_⟩
  · intro x p hp hb
    have good := List.all_eq_true.mp ((Bool.and_eq_true_iff _ _).mp (all_edges x)).1 p hp
    simp [horizontal, hb] at good
    apply (bond_kernel subZero _).mpr
    constructor
    · simp [slice, amp, good.1]
    · simp [slice, amp, good.2]
  · intro x p hp hb i j
    have good := List.all_eq_true.mp ((Bool.and_eq_true_iff _ _).mp (all_edges x)).2 p hp
    simp [vertical, hb] at good
    cases i <;> cases j
    · rfl
    · apply (subZero _ _).mpr
      simp [slice, amp, good]
    · apply (subZero _ _).mpr
      simp [slice, amp, good]
    · rfl

#print axioms nonzero_common_kernel
end Square4.Grid3

