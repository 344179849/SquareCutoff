import PlaneCutoff
import Mathlib.LinearAlgebra.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Constructions
noncomputable section
namespace Square4.Ranks
open PairGrid RankTwo Distinct SnakeBridge
open scoped BigOperators

def evaluate (f u : F) := ∑ x : Bool, ∑ y : Bool, f x y*u x y
def operator (H : Op) : F →ₗ[ℂ] F where
  toFun u := fun r s => evaluate (H r s) u
  map_add' u v := by funext r s; simp [evaluate,Fintype.sum_bool,mul_add]; ring
  map_smul' k u := by funext r s; simp [evaluate,Fintype.sum_bool]; ring

theorem ker_null (H : Op) (u : F) : u∈(LinearMap.ker (operator H)) ↔ Null H u :=
  ⟨fun h r s => congrFun (congrFun (LinearMap.mem_ker.mp h) r) s,
   fun h => LinearMap.mem_ker.mpr (funext fun r => funext fun s => h r s)⟩

def Single (H : Op) (f : F) := ∀ u, Null H u ↔ evaluate f u=0
def matrixRank (H : Op) := FiniteDimensional.finrank ℂ (LinearMap.range (operator H))

theorem rank_nullity (H : Op) : matrixRank H+FiniteDimensional.finrank ℂ (LinearMap.ker (operator H))=4 := by
  have h := (operator H).finrank_range_add_finrank_ker
  have d : FiniteDimensional.finrank ℂ F=4 := by
    rw [FiniteDimensional.finrank_pi_fintype]; simp [FiniteDimensional.finrank_pi,Fintype.sum_bool]
  exact h.trans d

theorem extract_line (H : Op) (h : FiniteDimensional.finrank ℂ (LinearMap.ker (operator H))≤1) :
    ∃ A, RankThree.Line H A := by
  let K := (LinearMap.ker (operator H))
  obtain ⟨v,hv⟩ := finrank_le_one_iff.mp h
  refine ⟨v.val,?_⟩
  intro u; rw [←ker_null]
  constructor
  · intro hu
    obtain ⟨s,e⟩ := hv ⟨u,hu⟩
    exact ⟨s,fun i j => congrArg (fun k : K => k.val i j) e.symm⟩
  · rintro ⟨s,e⟩
    have eq : u=s • v.val := funext fun i => funext fun j => e i j
    rw [eq]; exact K.smul_mem _ v.property

theorem extract_plane (H : Op) (h : FiniteDimensional.finrank ℂ (LinearMap.ker (operator H))=2) :
    ∃ A B, BasisOf (Null H) A B := by
  let K := (LinearMap.ker (operator H))
  let b := FiniteDimensional.finBasisOfFinrankEq ℂ K h
  refine ⟨(b 0).val,(b 1).val,?_,?_⟩
  · intro u; rw [←ker_null]
    constructor
    · intro hu
      let w : K := ⟨u,hu⟩
      have eq := b.sum_repr w
      rw [Fin.sum_univ_two] at eq
      exact ⟨b.repr w 0,b.repr w 1,fun i j => congrArg (fun k : K => k.val i j) eq.symm⟩
    · rintro ⟨s,t,e⟩
      have eq : u=s • (b 0).val+t • (b 1).val := funext fun i => funext fun j => e i j
      rw [eq]; exact K.add_mem (K.smul_mem _ (b 0).property) (K.smul_mem _ (b 1).property)
  · intro s t e
    have eq : s • b 0+t • b 1=0 := Subtype.ext (funext fun i => funext fun j => e i j)
    have comb : (∑ i : Fin 2, (![s,t] i) • b i)=0 := by rw [Fin.sum_univ_two]; exact eq
    have all := Fintype.linearIndependent_iff.mp b.linearIndependent (![s,t]) comb
    exact ⟨all 0,all 1⟩

theorem small_output (H : Op) (h : matrixRank H≤1) : ∃ f, Single H f := by
  let R := (LinearMap.range (operator H))
  obtain ⟨v,hv⟩ := finrank_le_one_iff.mp h
  have detect : ∃ r s, ∀ w : R, w.val r s=0 → w.val=0 := by
    by_cases z : ∃ r s, v.val r s≠0
    · obtain ⟨r,s,nz⟩ := z
      refine ⟨r,s,?_⟩
      intro w dead; obtain ⟨t,ht⟩ := hv w
      have c : t*v.val r s=0 := (congrArg (fun a : R => a.val r s) ht).trans dead
      have k := (mul_eq_zero.mp c).resolve_right nz
      subst t; simpa using (congrArg Subtype.val ht).symm
    · push_neg at z
      refine ⟨false,false,?_⟩
      intro w _; obtain ⟨t,ht⟩ := hv w
      funext i j
      have e : t*v.val i j=w.val i j := congrArg (fun a : R => a.val i j) ht
      simpa [z] using e.symm
  obtain ⟨r,s,test⟩ := detect
  exact ⟨H r s,fun u => ⟨fun z => z r s,fun z => (ker_null H u).mp
    (LinearMap.mem_ker.mpr (test ⟨_,⟨u,rfl⟩⟩ z))⟩⟩

theorem large_rank {H Vt : Op} (rank : 2≤matrixRank H ∨ 2≤matrixRank Vt)
    (h : FF 4 H Vt) : ∀ n, FF n H Vt := by
  have first (A B : Op) (r : 2≤matrixRank A) (k : FF 4 A B) : ∀ n, FF n A B := by
    have bound := rank_nullity A
    by_cases d : FiniteDimensional.finrank ℂ (LinearMap.ker (operator A))=2
    · obtain ⟨P,Q,b⟩ := extract_plane A d; exact Plane.plane_cutoff b k
    · apply Axes.either_line (by decide : 3≤4) (Or.inl (extract_line A (by omega))) k
  rcases rank with e|e
  · exact first H Vt e h
  · exact fun n => Axes.flipFF (first Vt H e (Axes.flipFF h) n)

theorem sharp_high_rank : IsLeast {d : Nat | ∀ H Vt, Positive H → Positive Vt →
    (2≤matrixRank H ∨ 2≤matrixRank Vt) → FF d H Vt → ∀ n, FF n H Vt} 4 := by
  constructor
  · intro H Vt _ _; exact large_rank
  · intro d hd; apply sharp_positive_secant.2
    intro H Vt hH hV sec
    obtain ⟨A,B,z,w,p,_,_,_,_⟩ := sec
    apply hd H Vt hH hV (Or.inl ?_)
    by_contra! bad
    -- Rank-nullity and the two-dimensional kernel basis identify rank two.
    let b₀ : (LinearMap.ker (operator H)) := ⟨A,(ker_null H A).mpr ((p.1 _).mpr ⟨1,0,fun _ _ => by simp⟩)⟩
    let b₁ : (LinearMap.ker (operator H)) := ⟨B,(ker_null H B).mpr ((p.1 _).mpr ⟨0,1,fun _ _ => by simp⟩)⟩
    let v : Fin 2 → LinearMap.ker (operator H) := ![b₀,b₁]
    have sp : Submodule.span ℂ (Set.range v)=⊤ := by
      apply top_unique; intro u _
      obtain ⟨s,t,e⟩ := (p.1 _).mp ((ker_null H _).mp u.property)
      have eq : u=s • v 0 + t • v 1 := Subtype.ext (funext fun i => funext fun j => e i j)
      rw [eq]; exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0,rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1,rfl⟩))
    have dim := finrank_range_le_card (R := ℂ) v
    change FiniteDimensional.finrank ℂ (Submodule.span ℂ (Set.range v))≤2 at dim
    rw [sp,finrank_top] at dim
    have rn := rank_nullity H
    omega

#print axioms large_rank
#print axioms sharp_high_rank
end Square4.Ranks
