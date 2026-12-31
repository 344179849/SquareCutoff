import Tuple
noncomputable section
namespace Square4.Distinct
open RankTwo PairGrid SnakeBridge
open scoped BigOperators

def flat (p : Fin 4 × Fin 4) : Site := ⟨4*p.1.val+p.2.val,by omega⟩
def unflat (k : Site) : Fin 4 × Fin 4 := (⟨k.val/4,by omega⟩,⟨k.val%4,by omega⟩)
private theorem uf : ∀ p, unflat (flat p)=p := by decide
private theorem fu : ∀ k, flat (unflat k)=k := by decide

private theorem castK {ψ : ((Fin 4 × Fin 4) → Bool) → ℂ} {A : Op} {i j : Site}
    (h : K A ψ (unflat i) (unflat j)) :
    K A (fun τ => ψ (fun p => τ (flat p))) i j := by
  intro τ
  have eq (x y : Bool) : (fun p => put τ i j x y (flat p))=
      put (fun p => τ (flat p)) (unflat i) (unflat j) x y := by
    funext p
    have iff (k : Site) : flat p=k ↔ p=unflat k :=
      ⟨fun e => (uf p).symm.trans (congrArg unflat e),fun e => e ▸ fu k⟩
    simp [put,Function.update,iff]
  change Null A (fun x y => ψ (fun p => put τ i j x y (flat p)))
  simp_rw [eq]
  exact h _

theorem productK {I : Type} [Fintype I] [DecidableEq I] (g : I → V) {A : Op}
    {i j : I} (ne : i≠j) (h : Null A (Product (g i) (g j))) : K A (tensor g) i j := by
  intro σ r s
  have e := tensor_kill (g := g) ne (f := A r s) (by simpa [Product,pair,mul_assoc] using h r s)
  by_cases non : ∃ x y, A r s x y≠0
  · obtain ⟨x,y,hx⟩ := non
    exact (mul_eq_zero.mp (e σ x y)).resolve_left (by simpa using hx)
  · push_neg at non; simp [non]

private theorem liveRow {L : F} (h : D L≠0) (k : Bool) : NZ (L k) := by
  by_contra! e
  simp only [NZ,not_exists,not_not] at e
  cases k <;> exact h (by simp [D,Det,e])

theorem cutoff_with_mode {H Vt : Op} {L R : F} (p : Plane H L R)
    (hL : D L≠0) (hR : D R≠0) {ψ : ((Fin 4 × Fin 4) → Bool) → ℂ}
    (nz : ∃ σ, ψ σ≠0) (ker : Grid 4 H Vt ψ) :
    ∃ k, Null H (Product (R k) (L k)) ∧ ∀ n, ∃ Φ, (∃ σ, Φ σ≠0) ∧ Grid n H Vt Φ := by
  let χ : KetN 16 := fun τ => ψ (fun s => τ (flat s))
  have live : ∃ τ, χ τ≠0 := by
    obtain ⟨σ,hσ⟩ := nz
    exact ⟨fun i => σ (unflat i),by simpa [χ,uf] using hσ⟩
  have h (i : Site) (bnd : i.val%4<3) : K H χ i (i+1) := by
    apply castK
    have rows := (by decide : ∀ i : Site, i.val%4<3 → (unflat (i+1)).1=(unflat i).1) i bnd
    have cols := (by decide : ∀ i : Site, i.val%4<3 → (unflat (i+1)).2.val=(unflat i).2.val+1) i bnd
    convert ker.1 (unflat i).1 (unflat i).2 (unflat (i+1)).2 cols using 2
  have v (i : Site) (bnd : i.val<12) : K Vt χ i (i+4) := by
    apply castK
    have cols := (by decide : ∀ i : Site, i.val<12 → (unflat (i+4)).2=(unflat i).2) i bnd
    have rows := (by decide : ∀ i : Site, i.val<12 → (unflat (i+4)).1.val=(unflat i).1.val+1) i bnd
    convert ker.2 (unflat i).1 (unflat i).2 (unflat (i+4)).1 rows using 2
  obtain ⟨σ,line,external⟩ := same_tuple p hL hR live h
  let valid := fun k : Bool => Null H (Product (R k) (L k))
  have first (k : Bool) : Null H (Product (L k) (R k)) := by
    apply (p.1 _).mpr
    cases k
    · exact ⟨1,0,fun i j => by simp⟩
    · exact ⟨0,1,fun i j => by simp⟩
  let Rel := fun k l : Bool => valid k ∧ valid l ∧ Null Vt (Product (L k) (L l)) ∧
    Null Vt (Product (R k) (R l))
  have ab0 : σ 0=σ 1 := line 0
  have mid0 : Null H (Product (R (σ 1)) (L (σ 2))) :=
    external H 1 2 (by decide) (by decide) (by decide) (h 1 (by decide))
  have eq0 := fourth_site p hL hR _ _ mid0
  have ok0 : valid (σ 0) := by simpa only [valid,← eq0,← ab0] using mid0
  have ab1 : σ 4=σ 5 := line 4
  have mid1 : Null H (Product (R (σ 5)) (L (σ 6))) :=
    external H 5 6 (by decide) (by decide) (by decide) (h 5 (by decide))
  have eq1 := fourth_site p hL hR _ _ mid1
  have ok1 : valid (σ 4) := by simpa only [valid,← eq1,← ab1] using mid1
  have ab2 : σ 8=σ 9 := line 8
  have mid2 : Null H (Product (R (σ 9)) (L (σ 10))) :=
    external H 9 10 (by decide) (by decide) (by decide) (h 9 (by decide))
  have eq2 := fourth_site p hL hR _ _ mid2
  have ok2 : valid (σ 8) := by simpa only [valid,← eq2,← ab2] using mid2
  have link0 : Rel (σ 0) (σ 4) := by
    refine ⟨ok0,ok1,?_,?_⟩
    · exact external Vt 0 4 (by decide) (by decide) (by decide) (v 0 (by decide))
    · rw [ab0,ab1]
      exact external Vt 1 5 (by decide) (by decide) (by decide) (v 1 (by decide))
  have link1 : Rel (σ 4) (σ 8) := by
    refine ⟨ok1,ok2,?_,?_⟩
    · exact external Vt 4 8 (by decide) (by decide) (by decide) (v 4 (by decide))
    · rw [ab1,ab2]
      exact external Vt 5 9 (by decide) (by decide) (by decide) (v 5 (by decide))
  obtain ⟨t,path⟩ := Transfer.infinite_walk Rel link0 link1
  refine ⟨t 0,(path 0).1,?_⟩
  let g : Nat → Nat → V := fun i j => Bool.rec (L (t i)) (R (t i)) (Transfer.parity j)
  have hor (i j : Nat) : Null H (Product (g i j) (g i (j+1))) := by
    cases e : Transfer.parity j <;> simp [g,Transfer.parity,e]
    · exact first _
    · exact (path i).1
  have ver (i j : Nat) : Null Vt (Product (g i j) (g (i+1) j)) := by
    cases e : Transfer.parity j <;> simp [g,e]
    · exact (path i).2.2.1
    · exact (path i).2.2.2
  intro n
  let vec : (Fin n × Fin n) → V := fun s => g s.1.val s.2.val
  refine ⟨tensor vec,?_,?_,?_⟩
  · have good (s) : NZ (vec s) := by
      cases e : Transfer.parity s.2.val <;> simp only [vec,g,e]
      · exact liveRow hL _
      · exact liveRow hR _
    exact ⟨fun s => Classical.choose (good s),Finset.prod_ne_zero_iff.mpr
      (fun s _ => Classical.choose_spec (good s))⟩
  · intro i j k hk
    apply productK
    · intro e; have := congrArg (fun p : Fin n × Fin n => p.2.val) e; dsimp at this; omega
    simpa [vec,hk] using hor i.val j.val
  · intro i j k hk
    apply productK
    · intro e; have := congrArg (fun p : Fin n × Fin n => p.1.val) e; dsimp at this; omega
    simpa [vec,hk] using ver i.val j.val

theorem distinct_cutoff {H Vt : Op} {L R : F} (p : Plane H L R)
    (hL : D L≠0) (hR : D R≠0) {ψ : ((Fin 4 × Fin 4) → Bool) → ℂ}
    (nz : ∃ σ, ψ σ≠0) (ker : Grid 4 H Vt ψ) :
    ∀ n, ∃ Φ, (∃ σ, Φ σ≠0) ∧ Grid n H Vt Φ := by
  obtain ⟨_,_,all⟩ := cutoff_with_mode p hL hR nz ker
  exact all

#print axioms distinct_cutoff
end Square4.Distinct
