import SnakeExtract
import Mobius
import SquareTransfer
import Mathlib.Tactic.IntervalCases

noncomputable section
namespace Square4.SnakeBridge
open PairGrid
open scoped BigOperators

def ray (v : V) : Option ℂ := if v true=0 then none else some (v false/v true)
def rep (x : Option ℂ) : V := fun b =>
  if b then (if x.isSome then 1 else 0) else x.getD 1

theorem rep_nz (x : Option ℂ) : NZ (rep x) := by
  cases x with
  | none => exact ⟨false,one_ne_zero⟩
  | some z => exact ⟨true,one_ne_zero⟩

theorem ray_rep (x : Option ℂ) : ray (rep x)=x := by cases x <;> simp [rep,ray]

theorem ray_eq {u v : V} (hu : NZ u) (hv : NZ v) :
    ray u=ray v ↔ Det u v=0 := by
  by_cases a : u true=0 <;> by_cases b : v true=0
  · simp [ray,Det,a,b]
  · have ne : u false≠0 := by obtain ⟨k,h⟩ := hu; cases k <;> simp_all
    simp [ray,Det,a,b,ne]
  · have ne : v false≠0 := by obtain ⟨k,h⟩ := hv; cases k <;> simp_all
    simp [ray,Det,a,b,ne]
  · simp [ray,Det,a,b,div_eq_div_iff a b,sub_eq_zero,mul_comm]

def tr (f : F) : F
  | false,false => f false true
  | false,true => f true true
  | true,false => -f false false
  | true,true => -f true false

theorem tr_det (f : F) : detF (tr f)=detF f := by simp [detF,tr]; ring
private theorem mapped_det (M : F) (u v : V) :
    Det (applyF M u) (applyF M v)=detF M*Det u v := by
  simp only [Det,applyF,detF,Fintype.sum_bool]; ring

private theorem mapped_nz {M : F} (hm : detF M≠0) {v : V} (hv : NZ v) : NZ (applyF M v) := by
  by_contra! bad
  have h : ∀ k, applyF M v k=0 := by simpa [NZ] using bad
  obtain ⟨k,hk⟩ := hv
  have eq := mapped_det M v (basis (!k))
  simp only [h,Det,zero_mul,sub_self,eq_comm (a := (0:ℂ)),mul_eq_zero] at eq
  cases k <;> simp_all [basis]

def action (M : F) (x : Option ℂ) := ray (applyF M (rep x))

private theorem ray_action {M : F} (hm : detF M≠0) {v : V} (hv : NZ v) :
    action M (ray v)=ray (applyF M v) := by
  apply (ray_eq (mapped_nz hm (rep_nz _)) (mapped_nz hm hv)).mpr
  rw [mapped_det, (ray_eq (rep_nz _) hv).mp (ray_rep _),mul_zero]

theorem inj_action {M : F} (hm : detF M≠0) : Function.Injective (action M) := by
  intro x y e
  have z := (ray_eq (mapped_nz hm (rep_nz x)) (mapped_nz hm (rep_nz y))).mp e
  rw [mapped_det] at z
  simpa [ray_rep] using (ray_eq (rep_nz x) (rep_nz y)).mpr ((mul_eq_zero.mp z).resolve_left hm)

theorem next_ray {f : F} (hf : detF f≠0) {u v : V} (hu : NZ u) (hv : NZ v) :
    ray v=action (tr f) (ray u) ↔ pair f u v=0 := by
  rw [ray_action (tr_det f ▸ hf) hu,eq_comm,ray_eq (mapped_nz (tr_det f ▸ hf) hu) hv]
  have eq : Det (applyF (tr f) u) v=pair f u v := by
    simp only [Det,pair,applyF,tr,Fintype.sum_bool]; ring
  rw [eq]

def mm (M N : F) (i j : Bool) := ∑ k : Bool, M i k*N k j
private theorem comp (M N : F) (v : V) :
    applyF M (applyF N v)=applyF (mm M N) v := by
  funext i; simp [applyF,mm,Fintype.sum_bool]; ring

private theorem comm_cases {M N : F} (hm : detF M≠0) (hn : detF N≠0) :
    (∀ x, action M (action N x)=action N (action M x)) ∨
      (∀ a b z, action M (action N a)=action N (action M a) →
       action M (action N b)=action N (action M b) →
       action M (action N z)=action N (action M z) → b≠a → z=a ∨ z=b) := by
  let L := mm M N
  let R := mm N M
  let a := L false false; let b := L false true
  let c := L true false; let d := L true true
  let e := R false false; let f := R false true
  let g := R true false; let h := R true true
  have iffQ (x) : action M (action N x)=action N (action M x) ↔
      Mobius.Q (a*g-c*e) (a*h+b*g-c*f-d*e) (b*h-d*f) x=0 := by
    change action M (ray _)=action N (ray _) ↔ _
    rw [ray_action hm (mapped_nz hn (rep_nz x)),ray_action hn (mapped_nz hm (rep_nz x))]
    rw [ray_eq (mapped_nz hm (mapped_nz hn (rep_nz x))) (mapped_nz hn (mapped_nz hm (rep_nz x)))]
    rw [comp,comp,← Mobius.wedge_chart a b c d e f g h x]
    simp only [Det,applyF,Fintype.sum_bool,rep,Mobius.wedge]
    dsimp [a,b,c,d,e,f,g,h,L,R]
    ring_nf
  rcases Mobius.dichotomy (a*g-c*e) (a*h+b*g-c*f-d*e) (b*h-d*f) with all|two
  · exact Or.inl (fun x => (iffQ x).mpr (all x))
  · exact Or.inr (fun x y z hx hy hz => two _ _ _ ((iffQ x).mp hx) ((iffQ y).mp hy) ((iffQ z).mp hz))

def site (r c : Nat) : Site := pos (4*r+(if r%2=0 then c else 3-c))
theorem trans_pair (f : F) (u v : V) : pair (fun a b => f b a) v u=pair f u v := by
  simp only [pair,Fintype.sum_bool]; ring

theorem infinite_product (H Vt : F) (hH : detF H≠0) (hV : detF Vt≠0)
    (ψ : KetN 16) (hψ : Allowed H Vt ψ) (nz : ∃ σ, ψ σ≠0) :
    ∃ g : Nat → Nat → V, ∀ i j, NZ (g i j) ∧
      pair H (g i j) (g i (j+1))=0 ∧ pair Vt (g i j) (g (i+1) j)=0 := by
  obtain ⟨v,live,ok⟩ := actual_product H Vt hH hV ψ hψ nz
  let u := fun i j => ray (v (site i j))
  have horiz (i j : Nat) (hi : i<4) (hj : j<3) : u i (j+1)=action (tr H) (u i j) := by
    apply (next_ray hH (live _) (live _)).mpr
    interval_cases i <;> interval_cases j

    · exact ok (site 0 0) (site 0 (0+1)) (by decide)
    · exact ok (site 0 1) (site 0 (1+1)) (by decide)
    · exact ok (site 0 2) (site 0 (2+1)) (by decide)
    · exact (trans_pair H _ _).symm.trans (ok (site 1 (0+1)) (site 1 0) (by decide))
    · exact (trans_pair H _ _).symm.trans (ok (site 1 (1+1)) (site 1 1) (by decide))
    · exact (trans_pair H _ _).symm.trans (ok (site 1 (2+1)) (site 1 2) (by decide))
    · exact ok (site 2 0) (site 2 (0+1)) (by decide)
    · exact ok (site 2 1) (site 2 (1+1)) (by decide)
    · exact ok (site 2 2) (site 2 (2+1)) (by decide)
    · exact (trans_pair H _ _).symm.trans (ok (site 3 (0+1)) (site 3 0) (by decide))
    · exact (trans_pair H _ _).symm.trans (ok (site 3 (1+1)) (site 3 1) (by decide))
    · exact (trans_pair H _ _).symm.trans (ok (site 3 (2+1)) (site 3 2) (by decide))
  have vert (i j : Nat) (hi : i<3) (hj : j<4) : u (i+1) j=action (tr Vt) (u i j) := by
    apply (next_ray hV (live _) (live _)).mpr
    interval_cases i <;> interval_cases j
    · exact ok (site 0 0) (site (0+1) 0) (by decide)
    · exact ok (site 0 1) (site (0+1) 1) (by decide)
    · exact ok (site 0 2) (site (0+1) 2) (by decide)
    · exact ok (site 0 3) (site (0+1) 3) (by decide)
    · exact ok (site 1 0) (site (1+1) 0) (by decide)
    · exact ok (site 1 1) (site (1+1) 1) (by decide)
    · exact ok (site 1 2) (site (1+1) 2) (by decide)
    · exact ok (site 1 3) (site (1+1) 3) (by decide)
    · exact ok (site 2 0) (site (2+1) 0) (by decide)
    · exact ok (site 2 1) (site (2+1) 1) (by decide)
    · exact ok (site 2 2) (site (2+1) 2) (by decide)
    · exact ok (site 2 3) (site (2+1) 3) (by decide)
  have h₁ : detF (tr H)≠0 := tr_det H ▸ hH
  have h₂ : detF (tr Vt)≠0 := tr_det Vt ▸ hV
  obtain ⟨g,hg⟩ := Projective.square_extension u horiz vert
    (fun _ _ e => inj_action h₁ e) (fun _ _ e => inj_action h₂ e) (comm_cases h₁ h₂)
  refine ⟨fun i j => rep (g i j),?_⟩
  intro i j
  refine ⟨rep_nz _,(next_ray hH (rep_nz _) (rep_nz _)).mp ?_,
    (next_ray hV (rep_nz _) (rep_nz _)).mp ?_⟩
  · simpa only [ray_rep] using (hg i j).1
  · simpa only [ray_rep] using (hg i j).2

#print axioms infinite_product
end Square4.SnakeBridge
