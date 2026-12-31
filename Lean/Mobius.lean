import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.LinearCombination

namespace Square4.Mobius
-- none denotes infinity; some x denotes [x:1].
def Q (a b c : ℂ) : Option ℂ → ℂ
  | none => a
  | some x => a*x*x+b*x+c

private theorem slope {a b c x y : ℂ} (hx : a*x*x+b*x+c=0)
    (hy : a*y*y+b*y+c=0) (hne : x≠y) : a*(x+y)+b=0 := by
  have e : (x-y)*(a*(x+y)+b)=0 := by linear_combination hx-hy
  exact (mul_eq_zero.mp e).resolve_left (sub_ne_zero.mpr hne)

private theorem linear {b c x y : ℂ} (hx : b*x+c=0) (hy : b*y+c=0)
    (neq : x≠y) : b=0 ∧ c=0 := by
  have h : b*(x-y)=0 := by linear_combination hx-hy
  have hb := (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr neq)
  exact ⟨hb,by simpa [hb] using hx⟩

theorem three {a b c : ℂ} {x y z : Option ℂ}
    (xy : x≠y) (xz : x≠z) (yz : y≠z)
    (hx : Q a b c x=0) (hy : Q a b c y=0) (hz : Q a b c z=0) :
    a=0 ∧ b=0 ∧ c=0 := by
  cases x <;> cases y <;> cases z <;> simp_all [Q]
  · exact linear hy hz yz
  · exact linear hx hz xz
  · exact linear hx hy xy
  · rename_i x y z
    have h₁ := slope hx hy xy
    have h₂ := slope hx hz xz
    have h : a*(y-z)=0 := by linear_combination h₁-h₂
    have ha := (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr yz)
    have hb : b=0 := by simpa [ha] using h₁
    exact ⟨ha,hb,by simpa [ha,hb] using hx⟩

theorem dichotomy (a b c : ℂ) :
    (∀ x, Q a b c x=0) ∨ (∀ x y z, Q a b c x=0 → Q a b c y=0 →
       Q a b c z=0 → y≠x → z=x ∨ z=y) := by
  classical
  by_cases h : ∀ x, Q a b c x=0
  · exact Or.inl h
  right
  intro x y z hx hy hz yx
  by_contra! bad
  obtain ⟨rfl,rfl,rfl⟩ := three (Ne.symm yx) (Ne.symm bad.1) (Ne.symm bad.2) hx hy hz
  exact h (fun x => by cases x <;> simp [Q])

-- Wedge of the images of [u:v] under two complex 2x2 matrices.
def wedge (a b c d e f g h u v : ℂ) :=
  (a*u+b*v)*(g*u+h*v)-(c*u+d*v)*(e*u+f*v)

theorem wedge_chart (a b c d e f g h : ℂ) (x : Option ℂ) :
    wedge a b c d e f g h (x.getD 1) (if x.isSome then 1 else 0) =
    Q (a*g-c*e) (a*h+b*g-c*f-d*e) (b*h-d*f) x := by
  cases x <;> simp [wedge,Q] <;> ring

#print axioms three
#print axioms dichotomy
#print axioms wedge_chart
end Square4.Mobius
