import SharpSecant
import RankThree
noncomputable section
namespace Square4.Axes
open PairGrid RankTwo Distinct SnakeBridge
def transpose {n} (ψ : ((Fin n × Fin n) → Bool) → ℂ) :=
  fun σ : (Fin n × Fin n) → Bool => ψ (fun p => σ p.swap)

theorem grid_transpose {n : Nat} {H Vt : Op} {ψ : ((Fin n × Fin n) → Bool) → ℂ}
    (h : Grid n H Vt ψ) : Grid n Vt H (transpose ψ) := by
  have cov (σ : (Fin n × Fin n) → Bool) (p q : Fin n × Fin n) (x y : Bool) :
      (fun i => put σ p q x y i.swap) =
      put (fun i => σ i.swap) p.swap q.swap x y := by
    funext i
    have sw (r : Fin n × Fin n) : i.swap=r ↔ i=r.swap := by
      constructor
      · intro e; simpa using congrArg Prod.swap e
      · intro e; simp [e]
    simp [put,Function.update,sw]
  constructor
  · intro i j k hk σ
    change Null Vt (fun x y => ψ (fun p => put σ (i,j) (i,k) x y p.swap))
    simp_rw [cov]; exact h.2 j i k hk _
  · intro i j k hk σ
    change Null H (fun x y => ψ (fun p => put σ (i,j) (k,j) x y p.swap))
    simp_rw [cov]; exact h.1 j i k hk _

theorem flipFF {n : Nat} {H Vt : Op} (f : FF n H Vt) : FF n Vt H := by
  obtain ⟨ψ,⟨σ,nz⟩,h⟩ := f
  exact ⟨transpose ψ,⟨fun p => σ p.swap,by simpa [transpose] using nz⟩,grid_transpose h⟩

theorem either_two_roots {H Vt : Op} (p : Secant H ∨ Secant Vt)
    (h : FF 4 H Vt) : ∀ n, FF n H Vt := by
  rcases p with h₁|h₂
  · exact sharp_secant.1 H Vt h₁ h
  · exact fun n => flipFF (sharp_secant.1 Vt H h₂ (flipFF h) n)

def EitherPositiveTest (d : Nat) := ∀ H Vt, Positive H → Positive Vt →
  (Secant H ∨ Secant Vt) → FF d H Vt → ∀ n, FF n H Vt

theorem sharp_either : IsLeast {d : Nat | EitherPositiveTest d} 4 := by
  constructor
  · intro H Vt _ _; exact either_two_roots
  · intro d h; apply sharp_positive_secant.2
    intro H Vt hH hV p; exact h H Vt hH hV (Or.inl p)

theorem either_line {n : Nat} (hn : 3≤n) {H Vt : Op}
    (line : (∃ A, RankThree.Line H A) ∨ (∃ A, RankThree.Line Vt A))
    (h : FF n H Vt) : ∀ m, FF m H Vt := by
  rcases line with ⟨_,l⟩|⟨_,l⟩
  · obtain ⟨_,nz,h⟩ := h
    exact RankThree.line_cutoff hn l nz h
  · obtain ⟨_,nz,h⟩ := flipFF h
    exact fun m => flipFF (RankThree.line_cutoff hn l nz h m)

#print axioms sharp_either
#print axioms either_line
end Square4.Axes

