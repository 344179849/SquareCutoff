import SingularPlane
import Transfer
noncomputable section
namespace Square4.Distinct
open RankTwo SnakeBridge PairGrid
open scoped BigOperators
abbrev Plane (H : Op) (L R : F) :=
  BasisOf (Null H) (Product (L false) (R false)) (Product (L true) (R true))

def dual (L : F) : F := adj (fun x i => L i x)
def D (L : F) := Det (L false) (L true)
def dot (p v : V) := ∑ a : Bool, p a*v a
theorem biorth (L : F) (i k : Bool) :
    dot (dual L i) (L k) = if i=k then D L else 0 := by
  cases i <;> cases k <;> simp [dual,adj,dot,D,Det,Fintype.sum_bool] <;> ring

private theorem detdual (L : F) : detF (dual L)=D L := by simp [detF,D,dual,Det,adj]; ring

private theorem row_live {L : F} (h : D L≠0) (k : Bool) : NZ (L k) := by
  by_contra! e
  simp only [NZ,not_exists,not_not] at e
  cases k <;> exact h (by simp [D,Det,e])

private theorem dual_scalar {H : Op} {L R : F} (p : Plane H L R) {u : F} (hu : Null H u)
    (i : Bool) : ∃ s : ℂ, ∀ b, dot (dual L i) (fun a => u a b)=s*R i b := by
  obtain ⟨s,t,e⟩ := (p.1 u).mp hu
  have formula (b) : dot (dual L i) (fun a => u a b) =
      s*dot (dual L i) (L false)*R false b+t*dot (dual L i) (L true)*R true b := by
    simp only [dot,Fintype.sum_bool,e,Product]; ring
  cases i
  · exact ⟨s*D L,fun b => by simp [formula,biorth]⟩
  · exact ⟨t*D L,fun b => by simp [formula,biorth]⟩

private theorem dual_scalar_right {H : Op} {L R : F} (p : Plane H L R) {u : F} (hu : Null H u)
    (j : Bool) : ∃ t : ℂ, ∀ b, dot (dual R j) (u b)=t*L j b := by
  obtain ⟨s,t,e⟩ := (p.1 u).mp hu
  have formula (b) : dot (dual R j) (u b) =
      s*dot (dual R j) (R false)*L false b+t*dot (dual R j) (R true)*L true b := by
    simp only [dot,Fintype.sum_bool,e,Product]; ring
  cases j
  · exact ⟨s*D R,fun b => by simp [formula,biorth]⟩
  · exact ⟨t*D R,fun b => by simp [formula,biorth]⟩

def middle (L R : F) (w : Bool → Bool → Bool → ℂ) (i j : Bool) : V := fun b =>
    dot (dual R j) (fun c => dot (dual L i) (fun a => w a b c))

theorem three_sites {H : Op} {L R : F} (p : Plane H L R) (w : Bool → Bool → Bool → ℂ)
    (h₁ : ∀ c, Null H (fun a b => w a b c)) (h₂ : ∀ a, Null H (w a))
    (i j : Bool) : (∃ s : ℂ, ∀ b, middle L R w i j b=s*R i b) ∧
                    (∃ t : ℂ, ∀ b, middle L R w i j b=t*L j b) := by
  choose s hs using fun c => dual_scalar p (h₁ c) i
  choose t ht using fun a => dual_scalar_right p (h₂ a) j
  constructor
  · refine ⟨dot (dual R j) s,fun b => ?_⟩
    simp only [middle,dot,Fintype.sum_bool] at *
    rw [hs,hs]; ring
  · refine ⟨dot (dual L i) t,fun b => ?_⟩
    have flip : middle L R w i j b = dot (dual L i) (fun a => dot (dual R j) (w a b)) := by
      simp only [middle,dot,Fintype.sum_bool]; ring
    rw [flip]; simp only [dot,Fintype.sum_bool] at *; rw [ht,ht]; ring

private theorem proportionalRay {u v : V} (hu : NZ u) (hv : NZ v)
    (k : ℂ) (h : ∀ i, u i=k*v i) : ray u=ray v := by
  apply (ray_eq hu hv).mpr; simp only [Det,h]; ring

private theorem identify {H : Op} {L R : F} (p : Plane H L R)
    (hL : D L≠0) (hR : D R≠0) (a b : V) (ha : NZ a) (hb : NZ b)
    (h : Null H (Product a b)) :
    ∃ q, ray a=ray (L q) ∧ ray b=ray (R q) := by
  have hits : ∃ q, dot (dual L q) a ≠ 0 := by
    by_contra! e
    have x := e false; have y := e true
    simp only [dot,dual,adj,Fintype.sum_bool] at x y
    obtain ⟨k,hk⟩ := ha
    apply hk
    apply (mul_eq_zero.mp (show D L*a k=0 from ?_)).resolve_left hL
    cases k <;> unfold D Det
    · linear_combination L false false*x+L true false*y
    · linear_combination L false true*x+L true true*y
  obtain ⟨q,hq⟩ := hits
  obtain ⟨s,hs⟩ := dual_scalar p h q
  have e (i) : dot (dual L q) a*b i=s*R q i := by
    rw [← hs]; simp only [dot,Product,Fintype.sum_bool]; ring
  have br := proportionalRay hb (row_live hR q) (s/dot (dual L q) a) (fun i => by
    field_simp [hq]; linear_combination e i)
  have hitR : dot (dual R q) b≠0 := by
    have he (i) : b i=(s/dot (dual L q) a)*R q i := by field_simp [hq]; linear_combination e i
    have sn : s≠0 := by obtain ⟨i,hi⟩ := hb; intro z; exact hi (by simp [he,z])
    have d : dot (dual R q) b=(s/dot (dual L q) a)*dot (dual R q) (R q) := by
      simp only [dot,Fintype.sum_bool,he]; ring
    rw [d,biorth,if_pos rfl]; exact mul_ne_zero (div_ne_zero sn hq) hR
  obtain ⟨t,ht⟩ := dual_scalar_right p h q
  refine ⟨q,proportionalRay ha (row_live hL q) (t/dot (dual R q) b) (fun i => ?_),br⟩
  have d : dot (dual R q) b*a i=t*L q i := by
    rw [← ht]; simp only [dot,Product,Fintype.sum_bool]; ring
  field_simp [hitR]; linear_combination d

private theorem ray_inj {L : F} (h : D L≠0) : Function.Injective (fun i => ray (L i)) := by
  intro i j e
  have d := (ray_eq (row_live h i) (row_live h j)).mp e
  cases i <;> cases j <;> first | rfl | exact False.elim (h d) | exact False.elim (h (by dsimp [D,Det] at *; linear_combination -d))

theorem fourth_site {H : Op} {L R : F} (p : Plane H L R) (hL : D L≠0) (hR : D R≠0)
    (i j : Bool) (h : Null H (Product (R i) (L j))) : i=j := by
  obtain ⟨q,e,f⟩ := identify p hL hR _ _ (row_live hR i) (row_live hL j) h
  exact (Transfer.partial_bijection (fun k => ray (L k)) (fun k => ray (R k))
    (fun _ _ e => ray_inj hL e) (fun _ _ e => ray_inj hR e) i q j e f.symm).1

#print axioms three_sites
#print axioms fourth_site
end Square4.Distinct
