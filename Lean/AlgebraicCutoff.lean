import Exact
import Mathlib.RingTheory.Algebraic

namespace Square4.Cutoff
open RankTwo Distinct

def AlgebraicEntries (A : Op) := ∀ r s x y, IsAlgebraic ℚ (A r s x y)
def AlgebraicTest (d : Nat) := ∀ H Vt : Op, AlgebraicEntries H → AlgebraicEntries Vt →
  Positive H → Positive Vt → FF d H Vt → ∀ n, FF n H Vt

private theorem algebraic_example (A : Op) (h : A ∈ [exampleH,exampleV]) : AlgebraicEntries A := by
  intro r s x y
  rcases example_entries A h r s x y with z|z|z <;> rw [z]
  · exact isAlgebraic_zero
  · exact isAlgebraic_one
  · simpa using (isAlgebraic_int (R := ℚ) (A := ℂ) (-1))

theorem exact_algebraic_cutoff : IsLeast {d : Nat | AlgebraicTest d} 4 := by
  constructor
  · intro H Vt _ _ _ _; exact all_sizes H Vt
  · intro d hd
    by_contra! small
    exact example_fails (hd exampleH exampleV (algebraic_example _ (by simp)) (algebraic_example _ (by simp))
      example_positive.1 example_positive.2 (example_passes d (by omega)) 4)

/-- The shifted local term has a nonzero vector of energy zero. -/
def Grounded (H : Op) := ∃ u, (∃ x y, u x y≠0) ∧ Null H u

def OpenTest (d : Nat) := 2≤d ∧ ∀ H Vt : Op, AlgebraicEntries H → AlgebraicEntries Vt →
  Positive H → Positive Vt → Grounded H → Grounded Vt → FF d H Vt → ∀ n, 2≤n → FF n H Vt

theorem grounded_of_three {H Vt : Op} (h : FF 3 H Vt) : Grounded H ∧ Grounded Vt := by
  obtain ⟨ψ,⟨σ,nz⟩,h⟩ := h
  have witness (p q : Fin 3 × Fin 3) : ∃ x y, Slice ψ p q σ x y≠0 :=
    ⟨σ p,σ q,by simpa [Slice,SnakeBridge.put,Function.update_eq_self] using nz⟩
  exact ⟨⟨_,witness _ _,h.1 0 0 1 rfl σ⟩,⟨_,witness _ _,h.2 0 0 1 rfl σ⟩⟩

/-- Open squares of side at least two, with algebraic coefficients and both local minima zero. -/
theorem exact_open_cutoff : IsLeast {d : Nat | OpenTest d} 4 := by
  constructor
  · exact ⟨by decide,fun H Vt _ _ _ _ _ _ h n _ => all_sizes H Vt h n⟩
  · intro d hd
    by_contra! small
    have g := grounded_of_three (example_passes 3 (by decide))
    exact example_fails (hd.2 exampleH exampleV (algebraic_example _ (by simp))
      (algebraic_example _ (by simp)) example_positive.1 example_positive.2 g.1 g.2
      (example_passes d (by omega)) 4 (by decide))

#print axioms exact_open_cutoff
#print axioms exact_algebraic_cutoff
end Square4.Cutoff
