import MixedPhysical
noncomputable section
namespace Square4.Cutoff
open PairGrid SnakeBridge RankTwo Distinct Coordinates Implication Low Ranks
open scoped BigOperators

private theorem local_covectors {m : Nat} {ψ : KetN m} {i j : Fin m} (ij : i≠j)
    {a b : V} (h : Z ψ i j (Product a b)) : Local ψ i a j b := by
  intro σ
  let t := fun k => basis (σ k)
  have z := lift_test ψ _ ij h t
  unfold ev test at *
  convert z using 1
  apply Finset.sum_congr rfl
  intro τ _
  let T := replace t i j a b
  change ψ τ*(∏ k, T k (τ k))=_
  rw [←Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ j),
      ←Finset.prod_erase_mul (Finset.univ.erase j) _ (Finset.mem_erase.mpr ⟨ij,Finset.mem_univ _⟩)]
  have rest : (∏ k ∈ (Finset.univ.erase j).erase i,T k (τ k))=
      ∏ k ∈ (Finset.univ.erase j).erase i,t k (τ k) := by
    apply Finset.prod_congr rfl; intro k hk
    simp only [T,replace,Function.update_noteq (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)),
      Function.update_noteq (Finset.ne_of_mem_erase hk)]
  rw [rest]; simp only [T,replace,Function.update_same,Function.update_noteq ij,Product]; ring

private def patchSite (i : Fin 9) : Fin 4 × Fin 4 := (⟨i.val/3,by omega⟩,⟨i.val%3,by omega⟩)
theorem both_product (a b c d : V) (na : NZ a) (nb : NZ b) (nc : NZ c)
    (h : FF 4 (one (Product a b)) (one (Product c d))) :
    ∀ n, FF n (one (Product a b)) (one (Product c d)) := by
  obtain ⟨ψ,⟨σ,nz⟩,h⟩ := h
  let e : (Fin 4 × Fin 4) ≃ Site := ⟨flat,unflat,by decide,by decide⟩
  let χ := rename e ψ
  have live : ∃ τ, χ τ≠0 := ⟨fun i => σ (e.symm i),by simpa [χ,rename] using nz⟩
  let p := fun i => e (patchSite i)
  have ip : Function.Injective p := e.injective.comp (by decide : Function.Injective patchSite)
  have patch : Patch p χ a b c d := by
    constructor
    · intro i hi
      have pos := (by decide : ∀ i : Fin 9, i.val%3<2 → (patchSite (i+1)).1=(patchSite i).1 ∧
        (patchSite (i+1)).2.val=(patchSite i).2.val+1) i hi
      have ed : K (one (Product a b)) ψ (patchSite i) (patchSite (i+1)) := by
        change K _ ψ ((patchSite i).1,(patchSite i).2) ((patchSite (i+1)).1,(patchSite (i+1)).2)
        rw [pos.1]; exact h.1 _ _ _ pos.2
      exact local_covectors (ip.ne ((by decide : ∀ i : Fin 9, i≠i+1) i))
        (fun σ => renameK e ed σ false false)
    · intro i hi
      have pos := (by decide : ∀ i : Fin 9, i.val<6 → (patchSite (i+3)).2=(patchSite i).2 ∧
        (patchSite (i+3)).1.val=(patchSite i).1.val+1) i hi
      have ed : K (one (Product c d)) ψ (patchSite i) (patchSite (i+3)) := by
        change K _ ψ ((patchSite i).1,(patchSite i).2) ((patchSite (i+3)).1,(patchSite (i+3)).2)
        rw [pos.1]; exact h.2 _ _ _ pos.2
      exact local_covectors (ip.ne ((by decide : ∀ i : Fin 9, i≠i+3) i))
        (fun σ => renameK e ed σ false false)
  obtain ⟨g,good⟩ := quantum_to_tile ip na nb nc patch live
  have val (p q : V) : dot p (perp q)=Det p q := by simp [dot,perp,Det,Fintype.sum_bool]; ring
  apply pure_grid (fun i j => perp (g i j)) (fun i j => perp_nz (good i j).1)
  · intro i j; rw [one_pair,factor_pair,val,val,mul_eq_zero]; exact (good i j).2.1
  · intro i j; rw [one_pair,factor_pair,val,val,mul_eq_zero]; exact (good i j).2.2

private theorem kill_one {I : Type} [DecidableEq I] (ψ : (I → Bool) → ℂ) (i j : I) (f : F) :
    kill ψ f i j ↔ K (one f) ψ i j := by
  constructor
  · intro h σ _ _
    by_cases live : ∃ r s, f r s≠0
    · obtain ⟨r,s,z⟩ := live; exact (mul_eq_zero.mp (h σ r s)).resolve_left (by simpa using z)
    · push_neg at live; simp [one,live]
  · intro h σ r s; rw [show SnakeBridge.residual ψ f i j σ=0 from h σ false false,mul_zero]

private theorem ff_outer (n : Nat) (f g : F) :
    FF n (one f) (one g) ↔ ∃ ψ, (∃ σ, ψ σ≠0) ∧ GridN n f g ψ := by
  constructor
  · rintro ⟨ψ,nz,h⟩
    exact ⟨ψ,nz,fun i j k e => (kill_one ..).mpr (h.1 i j k e),fun i j k e => (kill_one ..).mpr (h.2 i j k e)⟩
  · rintro ⟨ψ,nz,h⟩
    exact ⟨ψ,nz,fun i j k e => (kill_one ..).mp (h.1 i j k e),fun i j k e => (kill_one ..).mp (h.2 i j k e)⟩

private theorem singular (f : F) : detF f=0 → f=0 ∨ ∃ a b, NZ a ∧ NZ b ∧ f=Product a b := by
  intro d
  by_cases z : f=0
  · exact Or.inl z
  obtain ⟨a,b,e⟩ := factor_matrix f d
  have live : ∃ i j, f i j≠0 := by by_contra! no; exact z (funext fun i => funext fun j => no i j)
  obtain ⟨i,j,nz⟩ := live
  rw [e] at nz; change a i*b j≠0 at nz
  exact Or.inr ⟨a,b,⟨i,left_ne_zero_of_mul nz⟩,⟨j,right_ne_zero_of_mul nz⟩,e⟩

theorem low_rank (f g : F) (h : FF 4 (one f) (one g)) : ∀ n, FF n (one f) (one g) := by
  by_cases sf : detF f=0
  · rcases singular f sf with rfl|⟨a,b,na,nb,rfl⟩
    · obtain ⟨v,nv,ok⟩ := quad g; exact uniform _ _ nv (by simp [pair]) ok
    · by_cases sg : detF g=0
      · rcases singular g sg with rfl|⟨c,d,nc,_,rfl⟩
        · obtain ⟨v,nv,ok⟩ := quad (Product a b); exact uniform _ _ nv ok (by simp [pair])
        · exact both_product a b c d na nb nc h
      · exact fun n => Axes.flipFF (MixedPhysical.mixed g a b sg na nb (Axes.flipFF h) n)
  · by_cases sg : detF g=0
    · rcases singular g sg with rfl|⟨a,b,na,nb,rfl⟩
      · obtain ⟨v,nv,ok⟩ := quad f; exact uniform _ _ nv ok (by simp [pair])
      · exact MixedPhysical.mixed f a b sf na nb h
    · obtain ⟨ψ,nz,k⟩ := (ff_outer _ _ _).mp h
      exact fun n => (ff_outer _ _ _).mpr (two_entangled f g sf sg nz k n)

theorem all_sizes (H Vt : Op) (h : FF 4 H Vt) : ∀ n, FF n H Vt := by
  by_cases big : 2≤matrixRank H ∨ 2≤matrixRank Vt
  · exact large_rank big h
  · push_neg at big
    obtain ⟨f,hf⟩ := small_output H (by omega)
    obtain ⟨g,hg⟩ := small_output Vt (by omega)
    exact fun n => (ff_one hf hg).mpr (low_rank f g ((ff_one hf hg).mp h) n)

def UniversalTest (d : Nat) := ∀ H Vt : Op, Positive H → Positive Vt → FF d H Vt → ∀ n, FF n H Vt
theorem exact_qubit_cutoff : IsLeast {d : Nat | UniversalTest d} 4 := by
  constructor
  · intro H Vt _ _; exact all_sizes H Vt
  · intro d hd; apply sharp_positive_secant.2
    intro H Vt ph pv _; exact hd H Vt ph pv

#print axioms both_product
#print axioms all_sizes
#print axioms exact_qubit_cutoff
end Square4.Cutoff
