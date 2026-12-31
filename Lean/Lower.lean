import Lean

namespace Square4

abbrev Amp (K : Type) := Bool → Bool → Bool → Bool → K

-- An edge slice has zero 00 amplitude and equal 10 and 11 amplitudes.
def Edge {K : Type} (z : K) (f : Bool → Bool → K) : Prop :=
  f false false = z ∧ f true false = f true true

def Row {K : Type} (z : K) (f : Amp K) : Prop :=
  (∀ c d, Edge z (fun a b => f a b c d)) ∧
  (∀ a d, Edge z (fun b c => f a b c d)) ∧
  (∀ a b, Edge z (fun c d => f a b c d))

theorem row_kernel {K : Type} {z : K} {f : Amp K} (h : Row z f) :
    ∀ a b c d, f a b c d = z := by
  have q0 : f false false false false = z := (h.1 false false).1
  have q1 : f false false false true = z := (h.1 false true).1
  have q2 : f false false true false = z := (h.1 true false).1
  have q3 : f false false true true = z := (h.1 true true).1
  have q8 : f true false false false = z := (h.2.1 true false).1
  have q9 : f true false false true = z := (h.2.1 true true).1
  have q4 : f false true false false = z := (h.2.2 false true).1
  have q12 : f true true false false = z := (h.2.2 true true).1
  have q13 : f true true false true = z := Eq.trans (Eq.symm (h.1 false true).2) q9
  have q6 : f false true true false = z := Eq.trans (Eq.symm (h.2.1 false false).2) q4
  have q14 : f true true true false = z := Eq.trans (Eq.symm (h.2.1 true false).2) q12
  have q15 : f true true true true = z := Eq.trans (Eq.symm (h.2.1 true true).2) q13
  have q7 : f false true true true = z := Eq.trans (Eq.symm (h.2.2 false true).2) q6
  have q10 : f true false true false = z := Eq.trans ((h.1 true false).2) q14
  have q11 : f true false true true = z := Eq.trans ((h.1 true true).2) q15
  have q5 : f false true false true = z := Eq.trans ((h.2.1 false true).2) q7
  intro a b c d
  cases a <;> cases b <;> cases c <;> cases d <;> assumption

theorem square_kernel {K E : Type} {z : K} {ψ : E → Amp K}
    (h : ∀ e, Row z (ψ e)) : ∀ e a b c d, ψ e a b c d = z :=
  fun e => row_kernel (h e)

def row3 (a b _c : Bool) : Bool := !a && b

theorem row3_ok :
    (∀ c, Edge false (fun a b => row3 a b c)) ∧
    (∀ a, Edge false (fun b c => row3 a b c)) := by
  constructor <;> intro x <;> cases x <;> exact ⟨rfl, rfl⟩

#print axioms row_kernel
#print axioms square_kernel
#print axioms row3_ok
end Square4
