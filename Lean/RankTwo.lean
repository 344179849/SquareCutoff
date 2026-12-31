import SnakeCutoff
noncomputable section
namespace Square4.RankTwo
open SnakeBridge PairGrid
open scoped BigOperators

abbrev Op := Bool → Bool → F
def Null (A : Op) (u : F) := ∀ r s, ∑ x : Bool, ∑ y : Bool, A r s x y*u x y=0
def Slice {I : Type} [DecidableEq I] (ψ : (I → Bool) → ℂ) (i j : I)
    (σ : I → Bool) : F := fun x y => ψ (put σ i j x y)
def K {I : Type} [DecidableEq I] (A : Op) (ψ : (I → Bool) → ℂ) (i j : I) :=
  ∀ σ, Null A (Slice ψ i j σ)
def Grid (n : Nat) (A B : Op) (ψ : ((Fin n × Fin n) → Bool) → ℂ) :=
  (∀ i j k : Fin n, k.val=j.val+1 → K A ψ (i,j) (i,k)) ∧
  (∀ i j k : Fin n, k.val=i.val+1 → K B ψ (i,j) (k,j))

-- Ordinary row-major 2 x 2 patch, any other sites are fixed spectators.
abbrev Block := Bool → Bool → Bool → Bool → ℂ
def PatchOK (H Vt : Op) (w : Block) :=
  (∀ c d, Null H (fun a b => w a b c d)) ∧
  (∀ a b, Null H (fun c d => w a b c d)) ∧
  (∀ b d, Null Vt (fun a c => w a b c d))

private theorem extract_patch {n : Nat} (hn : 2≤n) {H Vt : Op}
    {ψ : ((Fin n × Fin n) → Bool) → ℂ} (nz : ∃ σ, ψ σ≠0) (h : Grid n H Vt ψ) :
    ∃ w : Block, (∃ a b c d, w a b c d≠0) ∧ PatchOK H Vt w := by
  obtain ⟨σ,live⟩ := nz
  let z : Fin n := ⟨0,by omega⟩
  let o : Fin n := ⟨1,by omega⟩
  let P := (z,z); let Q := (z,o); let R := (o,z); let T := (o,o)
  have pq : P≠Q := by simp [P,Q,z,o]
  have pr : P≠R := by simp [P,R,z,o]
  have pt : P≠T := by simp [P,T,z,o]
  have qr : Q≠R := by simp [Q,R,z,o]
  have qt : Q≠T := by simp [Q,T,z,o]
  have rt : R≠T := by simp [R,T,z,o]
  let σ₄ := fun a b c d => put (put σ P Q a b) R T c d
  let w : Block := fun a b c d => ψ (σ₄ a b c d)
  have eq : σ₄ (σ P) (σ Q) (σ R) (σ T)=σ := by
    funext k
    by_cases x : k=T <;> by_cases y : k=R <;> by_cases u : k=Q <;> by_cases v : k=P <;>
      simp_all [σ₄,put,Function.update_noteq]
  refine ⟨w,⟨σ P,σ Q,σ R,σ T,by simpa [w,eq] using live⟩,?_,?_,?_⟩
  · intro c d
    have t := h.1 z z o rfl (σ₄ false false c d)
    have upd (x y : Bool) : put (σ₄ false false c d) P Q x y=σ₄ x y c d := by
      funext k
      by_cases g : k=T <;> by_cases f : k=R <;> by_cases e : k=Q <;> by_cases l : k=P <;>
        simp [σ₄,put,Function.update,g,f,e,l,pq,pr,pt,qr,qt,rt,Ne.symm pq,Ne.symm pr,Ne.symm pt,Ne.symm qr,Ne.symm qt,Ne.symm rt]
    change Null H (fun x y => ψ (put (σ₄ false false c d) P Q x y)) at t
    simpa only [upd,w] using t
  · intro a b
    have t := h.1 o z o rfl (σ₄ a b false false)
    have upd (x y : Bool) : put (σ₄ a b false false) R T x y=σ₄ a b x y := by
      funext k
      by_cases g : k=T <;> by_cases f : k=R <;> by_cases e : k=Q <;> by_cases l : k=P <;>
        simp [σ₄,put,Function.update,g,f,e,l,pq,pr,pt,qr,qt,rt,Ne.symm pq,Ne.symm pr,Ne.symm pt,Ne.symm qr,Ne.symm qt,Ne.symm rt]
    change Null H (fun x y => ψ (put (σ₄ a b false false) R T x y)) at t
    simpa only [upd,w] using t
  · intro b d
    have t := h.2 z z o rfl (σ₄ false b false d)
    have upd (x y : Bool) : put (σ₄ false b false d) P R x y=σ₄ x b y d := by
      funext k
      by_cases g : k=T <;> by_cases f : k=R <;> by_cases e : k=Q <;> by_cases l : k=P <;>
        simp [σ₄,put,Function.update,g,f,e,l,pq,pr,pt,qr,qt,rt,Ne.symm pq,Ne.symm pr,Ne.symm pt,Ne.symm qr,Ne.symm qt,Ne.symm rt]
    change Null Vt (fun x y => ψ (put (σ₄ false b false d) P R x y)) at t
    simpa only [upd,w] using t

private theorem uniform_grid {H Vt : Op} {u : V} (nz : NZ u)
    (h₁ : Null H (fun x y => u x*u y)) (h₂ : Null Vt (fun x y => u x*u y)) :
    ∀ n, ∃ Φ, (∃ σ, Φ σ≠0) ∧ Grid n H Vt Φ := by
  intro n
  let g : (Fin n × Fin n) → V := fun _ => u
  refine ⟨tensor g,?_,?_,?_⟩
  · obtain ⟨k,ne⟩ := nz
    exact ⟨fun _ => k,Finset.prod_ne_zero_iff.mpr (fun _ _ => ne)⟩
  · intro i j k hk σ r s
    have ne : (i,j)≠(i,k) := by intro e; have := congrArg (fun p : Fin n × Fin n => p.2.val) e; dsimp at this; omega
    have z := tensor_kill (g := g) ne (f := H r s) (by simpa [pair,g,mul_assoc] using h₁ r s)
    by_cases non : ∃ x y, H r s x y≠0
    · obtain ⟨x,y,hn⟩ := non
      exact (mul_eq_zero.mp (z σ x y)).resolve_left (by simpa using hn)
    · push_neg at non; simp [non]
  · intro i j k hk σ r s
    have ne : (i,j)≠(k,j) := by intro e; have := congrArg (fun p : Fin n × Fin n => p.1.val) e; dsimp at this; omega
    have z := tensor_kill (g := g) ne (f := Vt r s) (by simpa [pair,g,mul_assoc] using h₂ r s)
    by_cases non : ∃ x y, Vt r s x y≠0
    · obtain ⟨x,y,hn⟩ := non
      exact (mul_eq_zero.mp (z σ x y)).resolve_left (by simpa using hn)
    · push_neg at non; simp [non]

-- Pick a nonzero left-column vacuum slice by lexicographically maximizing the
-- two spectator excitations. Each hop transports a 1 to the right endpoint.
private theorem tangent_slice {H Vt : Op} {q : ℂ} {w : Block}
    (form : ∀ u, Null H u ↔ u true true=0 ∧ u true false=q*u false true)
    (nz : ∃ a b c d, w a b c d≠0) (p : PatchOK H Vt w) :
    ∃ b d, w false b false d≠0 ∧ w true b false d=0 ∧
      w false b true d=0 ∧ w true b true d=0 := by
  have t := fun c d => (form _).mp (p.1 c d)
  have s := fun a b => (form _).mp (p.2.1 a b)
  by_cases e₁ : w false true false true ≠ 0
  · exact ⟨true,true,e₁,(t false true).1,(s false true).1,(t true true).1⟩
  by_cases e₂ : w false true false false ≠ 0
  · exact ⟨true,false,e₂,(t false false).1,by simp_all [(s false true).2],(t true false).1⟩
  by_cases e₃ : w false false false true ≠ 0
  · exact ⟨false,true,e₃,by simp_all [(t false true).2],(s false false).1,(s true false).1⟩
  push_neg at e₁ e₂ e₃
  have z₁ := (t false false).2
  have z₂ := (s false false).2
  have z₃ := (t true false).2
  have z₄ := (s false true).2
  simp only [e₁,e₂,e₃,mul_zero] at z₁ z₂ z₄
  rw [z₄,mul_zero] at z₃
  refine ⟨false,false,?_,z₁,z₂,z₃⟩
  obtain ⟨a,b,c,d,h⟩ := nz
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp_all [(t _ _).1,(s _ _).1,(t _ _).2,(s _ _).2]

theorem tangent_cutoff {n : Nat} (hn : 2≤n) {H Vt : Op} {q : ℂ}
    (form : ∀ u, Null H u ↔ u true true=0 ∧ u true false=q*u false true)
    {ψ : ((Fin n × Fin n) → Bool) → ℂ} (nz : ∃ σ, ψ σ≠0) (h : Grid n H Vt ψ) :
    ∀ m, ∃ Φ, (∃ σ, Φ σ≠0) ∧ Grid m H Vt Φ := by
  obtain ⟨w,nw,p⟩ := extract_patch hn nz h
  obtain ⟨b,d,k,x,y,z⟩ := tangent_slice form nw p
  apply uniform_grid (u := basis false) ⟨false,by simp [basis]⟩
  · apply (form _).mpr
    simp [basis]
  · intro r s
    have e := p.2.2 b d r s
    simp [Fintype.sum_bool,x,y,z] at e
    simpa [Fintype.sum_bool,basis] using e.resolve_right k

theorem fixed_left_inclusion {n : Nat} (hn : 2≤n) {H Vt : Op} {a : V} (na : NZ a)
    (hh : Null H (fun x y => a x*a y))
    (form : ∀ u, Null H u → ∃ v : V, ∀ x y, u x y=a x*v y)
    {ψ : ((Fin n × Fin n) → Bool) → ℂ} (nz : ∃ σ, ψ σ≠0) (h : Grid n H Vt ψ) :
    ∀ m, ∃ Φ, (∃ σ, Φ σ≠0) ∧ Grid m H Vt Φ := by
  obtain ⟨w,⟨i,b,j,d,live⟩,p⟩ := extract_patch hn nz h
  have scale (x y : Bool) : w x b y d*a i*a j=w i b j d*a x*a y := by
    obtain ⟨v,hv⟩ := (form _) (p.1 y d)
    obtain ⟨u,hu⟩ := (form _) (p.2.1 i b)
    have e : w x b y d*a i=w i b y d*a x := by rw [hv x b,hv i b]; ring
    have f : w i b y d*a j=w i b j d*a y := by rw [hu y d,hu j d]; ring
    linear_combination a j*e+a x*f
  apply uniform_grid na
  · exact hh
  · intro r s
    apply (mul_eq_zero.mp (show w i b j d*_=0 from ?_)).resolve_left live
    calc
      _ = (∑ x : Bool, ∑ y : Bool, Vt r s x y*w x b y d)*a i*a j := by
        simp only [Fintype.sum_bool]
        linear_combination -Vt r s false false*scale false false -
          Vt r s false true*scale false true - Vt r s true false*scale true false -
          Vt r s true true*scale true true
      _ = 0 := by rw [p.2.2 b d r s,zero_mul,zero_mul]

theorem fixed_left_cutoff {n : Nat} (hn : 2≤n) {H Vt : Op} {a : V} (na : NZ a)
    (form : ∀ u, Null H u ↔ ∃ v : V, ∀ x y, u x y=a x*v y)
    {ψ : ((Fin n × Fin n) → Bool) → ℂ} (nz : ∃ σ, ψ σ≠0) (h : Grid n H Vt ψ) :
    ∀ m, ∃ Φ, (∃ σ, Φ σ≠0) ∧ Grid m H Vt Φ := by
  exact fixed_left_inclusion hn na ((form _).mpr ⟨a,fun _ _ => rfl⟩)
    (fun u => (form u).mp) nz h

#print axioms fixed_left_cutoff
#print axioms tangent_cutoff
end Square4.RankTwo
