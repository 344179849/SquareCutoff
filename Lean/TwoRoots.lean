import DistinctCutoff
noncomputable section
namespace Square4.Distinct
open RankTwo PairGrid SnakeBridge

def pencil (A B : F) (z : V) : F := fun i j => z false*A i j+z true*B i j

theorem rebase {W : F → Prop} {A B : F} (p : BasisOf W A B) {z w : V}
    (d : Det z w≠0) : BasisOf W (pencil A B z) (pencil A B w) := by
  constructor
  · intro f
    constructor
    · intro hf
      obtain ⟨s,t,e⟩ := (p.1 f).mp hf
      let v : V := fun b => if b then t else s
      obtain ⟨a,b,ab⟩ := generate d v
      have h₁ : s=a*z false+b*w false := ab false
      have h₂ : t=a*z true+b*w true := ab true
      exact ⟨a,b,fun i j => by rw [e,h₁,h₂]; unfold pencil; ring⟩
    · rintro ⟨s,t,e⟩
      apply (p.1 _).mpr
      exact ⟨s*z false+t*w false,s*z true+t*w true,fun i j => by rw [e]; unfold pencil; ring⟩
  · intro s t e
    obtain ⟨x,y⟩ := p.2 (s*z false+t*w false) (s*z true+t*w true) (fun i j => by
      have h := e i j; dsimp [pencil] at h; linear_combination h)
    constructor
    · apply (mul_eq_zero.mp (show Det z w*s=0 from ?_)).resolve_left d
      unfold Det; linear_combination w true*x-w false*y
    · apply (mul_eq_zero.mp (show Det z w*t=0 from ?_)).resolve_left d
      unfold Det; linear_combination z false*y-z true*x

theorem two_roots {H Vt : Op} {A B : F} (basis : BasisOf (Null H) A B)
    {z w : V} (distinct : Det z w≠0) (root₁ : detF (pencil A B z)=0)
    (root₂ : detF (pencil A B w)=0) (regular : ∃ t, Null H t ∧ detF t≠0)
    {ψ : ((Fin 4 × Fin 4) → Bool) → ℂ} (nz : ∃ σ, ψ σ≠0) (h : Grid 4 H Vt ψ) :
    ∀ n, ∃ Φ, (∃ σ, Φ σ≠0) ∧ Grid n H Vt Φ := by
  obtain ⟨a,b,ab⟩ := factor_matrix _ root₁
  obtain ⟨c,d,cd⟩ := factor_matrix _ root₂
  have p := rebase basis distinct
  rw [ab,cd] at p
  obtain ⟨t,ht,hn⟩ := regular
  obtain ⟨s,r,e⟩ := (p.1 _).mp ht
  have eq : detF t=s*r*Det a c*Det b d := by simp only [detF,e,Product,Det]; ring
  have left : Det a c≠0 := fun z => hn (by rw [eq,z]; ring)
  have right : Det b d≠0 := fun z => hn (by rw [eq,z]; ring)
  let L : F := fun i => if i then c else a
  let R : F := fun i => if i then d else b
  exact distinct_cutoff (L := L) (R := R) p left right nz h

#print axioms two_roots
end Square4.Distinct
