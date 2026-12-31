import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.LinearCombination

namespace Square4.Completion
abbrev Form := Bool → Bool → ℂ
def eval (f u : Form) := f false false * u false false + f false true * u false true +
  f true false * u true false + f true true * u true true

def compose (f g : Form) (i k : Bool) :=
  f i false * g true k - f i true * g false k

-- The remaining qubits may be fixed arbitrarily throughout.
theorem induced (f g : Form) (u : Bool → Bool → Bool → ℂ)
    (L : ∀ k, eval f (fun i j => u i j k)=0)
    (R : ∀ i, eval g (fun j k => u i j k)=0) :
    ∀ j, eval (compose f g) (fun i k => u i j k)=0 := by
  intro j
  have l₀ := L false
  have l₁ := L true
  have r₀ := R false
  have r₁ := R true
  unfold eval at *
  unfold compose
  cases j
  · linear_combination g true false * l₀ + g true true * l₁ -
        f false true * r₀ - f true true * r₁
  · linear_combination f false false * r₀ + f true false * r₁ -
        g false false * l₀ - g false true * l₁

#print axioms induced
end Square4.Completion
