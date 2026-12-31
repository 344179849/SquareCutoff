import Mathlib.Data.List.Perm
namespace Square4.Snake
private theorem counts (l : List Bool) : l.count false + l.count true = l.length := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    cases b <;> simp [List.count_cons] at * <;> omega

private theorem perm_value {A : Type} (ψ : List Bool → A)
    (swap : ∀ p x y q, (p++x::y::q).length=16 →
      ψ (p++x::y::q)=ψ (p++y::x::q))
    {l m : List Bool} (e : l.Perm m) : ∀ p : List Bool,
      (p++l).length=16 → ψ (p++l)=ψ (p++m) := by
  induction e with
  | nil => intro _ _; rfl
  | cons a _ ih =>
    intro p h
    simpa using ih (p++[a]) (by simpa using h)
  | swap x y q => exact fun p => swap p y x q
  | trans e _ ih jh =>
    intro p h
    exact (ih p h).trans (jh p (by simpa [List.length_append,← e.length_eq] using h))

def word (j : Nat) := List.replicate j true ++ List.replicate (16-j) false

theorem by_weight {A : Type} (ψ : List Bool → A)
    (swap : ∀ p x y q, (p++x::y::q).length=16 →
       ψ (p++x::y::q)=ψ (p++y::x::q))
    (l : List Bool) (hl : l.length=16) : ψ l = ψ (word (l.count true)) := by
  have count := counts l
  have eq : l.Perm (word (l.count true)) := by
    apply List.perm_iff_count.mpr
    intro b
    cases b <;> simp [word,List.count_replicate] <;> omega
  exact perm_value ψ swap eq [] hl

#print axioms by_weight
end Square4.Snake
