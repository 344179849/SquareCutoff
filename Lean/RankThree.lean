import SingularPlane
noncomputable section
namespace Square4.RankThree
open PairGrid RankTwo SnakeBridge

def Line (H : Op) (A : F) :=
  ∀ u, Null H u ↔ ∃ s : ℂ, ∀ i j, u i j=s*A i j

/-- The two overlapping one-dimensional kernels force the same single-site ray. -/
theorem overlap {H : Op} {A : F} (line : Line H A) (w : Bool → Bool → Bool → ℂ)
    (first : ∀ z, Null H (fun x y => w x y z)) (last : ∀ x, Null H (w x))
    (nz : ∃ i j k, w i j k≠0) :
    ∃ a : V, NZ a ∧ ∃ t : ℂ, t≠0 ∧ ∀ i j, A i j=t*(a i*a j) := by
  choose l hl using fun k => (line _).mp (first k)
  choose r hr using fun i => (line _).mp (last i)
  obtain ⟨i,j,k,live⟩ := nz
  have ri : r i≠0 := fun z => live (by rw [hr i j k,z,zero_mul])
  have lk : l k≠0 := fun z => live (by rw [hl k i j,z,zero_mul])
  have step (y z) : r i*A y z=l z*A i y := (hr i y z).symm.trans (hl z i y)
  let t := A i i/(r i*r i)
  have eq (y z) : A y z=t*(l y*l z) := by
    dsimp [t]; field_simp [ri]
    linear_combination r i*step y z + l z*step i y
  have ne : t≠0 := fun z => live (by rw [hl k i j,eq i j,z]; ring)
  exact ⟨l,⟨k,lk⟩,t,ne,eq⟩

theorem three_patch {n : Nat} (hn : 3≤n) {H Vt : Op}
    {ψ : ((Fin n × Fin n) → Bool) → ℂ} (nz : ∃ σ, ψ σ≠0) (h : Grid n H Vt ψ) :
    ∃ w : Bool → Bool → Bool → ℂ, (∃ i j k, w i j k≠0) ∧
      (∀ z, Null H (fun x y => w x y z)) ∧ (∀ x, Null H (w x)) := by
  obtain ⟨σ,live⟩ := nz
  let z : Fin n := ⟨0,by omega⟩
  let o : Fin n := ⟨1,by omega⟩
  let t : Fin n := ⟨2,by omega⟩
  let P := (z,z); let Q := (z,o); let T := (z,t)
  have pq : P≠Q := by simp [P,Q,z,o]
  have pt : P≠T := by simp [P,T,z,t]
  have qt : Q≠T := by simp [Q,T,z,o,t]
  let τ := fun a b c => Function.update (put σ P Q a b) T c
  let w := fun a b c => ψ (τ a b c)
  have eq : τ (σ P) (σ Q) (σ T)=σ := by simp [τ,put,Function.update_eq_self]
  have f (c) : Null H (fun a b => w a b c) := by
    have old := h.1 z z o rfl (τ false false c)
    change Null H (fun x y => ψ (put (τ false false c) P Q x y)) at old
    have upd (x y : Bool) : put (τ false false c) P Q x y=τ x y c := by
      funext k
      by_cases g : k=T <;> by_cases e : k=Q <;> by_cases l : k=P <;>
        simp [τ,put,Function.update,g,e,l,pq,pt,qt,Ne.symm pq,Ne.symm pt,Ne.symm qt]
    simpa only [upd,w] using old
  have v (a) : Null H (w a) := by
    have old := h.1 z o t rfl (τ a false false)
    change Null H (fun x y => ψ (put (τ a false false) Q T x y)) at old
    have upd (x y : Bool) : put (τ a false false) Q T x y=τ a x y := by
      funext k
      by_cases g : k=T <;> by_cases e : k=Q <;> by_cases l : k=P <;>
        simp [τ,put,Function.update,g,e,l,pq,pt,qt,Ne.symm pq,Ne.symm pt,Ne.symm qt]
    simpa only [upd,w] using old
  exact ⟨w,⟨σ P,σ Q,σ T,by simpa [w,eq] using live⟩,f,v⟩

theorem line_cutoff {n : Nat} (hn : 3≤n) {H Vt : Op} {A : F}
    (line : Line H A) {ψ : ((Fin n × Fin n) → Bool) → ℂ}
    (nz : ∃ σ, ψ σ≠0) (h : Grid n H Vt ψ) :
    ∀ m, ∃ Φ, (∃ τ, Φ τ≠0) ∧ Grid m H Vt Φ := by
  obtain ⟨w,live,f,v⟩ := three_patch hn nz h
  obtain ⟨a,na,r,nr,rep⟩ := overlap line w f v live
  apply fixed_left_inclusion (by omega) na _ _ nz h
  · apply (line _).mpr
    exact ⟨r⁻¹,fun i j => by rw [rep]; field_simp⟩
  · intro u hu
    obtain ⟨s,e⟩ := (line _).mp hu
    exact ⟨fun j => s*r*a j,fun i j => by rw [e,rep]; ring⟩

#print axioms overlap
#print axioms line_cutoff
end Square4.RankThree
