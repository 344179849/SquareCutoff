import Tangent
noncomputable section
namespace Square4.Plane
open PairGrid SnakeBridge RankTwo Distinct Coordinates
open scoped BigOperators

private def pack (u : F) : Pencil.M := ⟨u false false,u false true,u true false,u true true⟩

theorem product_basis {W : F → Prop} {A B : F} (p : BasisOf W A B)
    (reg : ∃ u, W u ∧ detF u≠0) :
    ∃ a b T, NZ a ∧ NZ b ∧ BasisOf W (Product a b) T ∧ detF T≠0 := by
  have root : ∃ z : V, NZ z ∧ detF (pencil A B z)=0 := by
    by_cases d : detF A=0
    · exact ⟨basis false,⟨false,by simp [basis]⟩,by simpa [pencil,basis,detF] using d⟩
    · obtain ⟨t,e⟩ := Pencil.affine_root (x := pack A) (y := pack B) d
      exact ⟨fun k => if k then 1 else t,⟨true,one_ne_zero⟩,by simpa [detF,pencil,Pencil.det,Pencil.mix,pack] using e⟩
  obtain ⟨z,zn,rz⟩ := root
  obtain ⟨T,hT,dT⟩ := reg
  obtain ⟨s,t,eT⟩ := (p.1 _).mp hT
  let w : V := fun k => if k then t else s
  have ew : pencil A B w=T := funext fun i => funext fun j => (eT i j).symm
  have indep : Det z w≠0 := by
    intro bad
    obtain ⟨k,hk⟩ := proportional zn bad
    have scale (i j) : pencil A B w i j=k*pencil A B z i j := by simp only [pencil,hk]; ring
    apply dT; rw [←ew]
    calc
      _ = k^2*detF (pencil A B z) := by simp only [detF,scale]; ring
      _ = 0 := by rw [rz,mul_zero]
  have pairBasis := rebase p indep
  obtain ⟨a,b,prod⟩ := factor_matrix _ rz
  rw [prod,ew] at pairBasis
  have na : NZ a := by
    by_contra! no; simp only [NZ,not_exists,not_not] at no
    exact one_ne_zero (pairBasis.2 1 0 (fun i j => by simp [Product,no])).1
  have nb : NZ b := by
    by_contra! no; simp only [NZ,not_exists,not_not] at no
    exact one_ne_zero (pairBasis.2 1 0 (fun i j => by simp [Product,no])).1
  exact ⟨a,b,T,na,nb,pairBasis,dT⟩

theorem expand_linear (B u v : F) (s t : ℂ) (i j : Bool) :
    expand B (fun x y => s*u x y+t*v x y) i j=s*expand B u i j+t*expand B v i j := by
  simp only [expand,Fintype.sum_bool]; ring

theorem expand_injective {B : F} (d : D B≠0) : Function.Injective (expand B) := by
  intro u v e
  have adjadj : adj (adj B)=B := by funext i j; cases i <;> cases j <;> simp [adj]
  have dd : D (adj B)=D B := by simp [D,Det,adj]; ring
  funext i j
  have x := expand_undo (adj B) u i j
  have y := expand_undo (adj B) v i j
  rw [adjadj,dd,e] at x; rw [adjadj,dd] at y
  exact mul_left_cancel₀ (pow_ne_zero _ d) (x.symm.trans y)

theorem expand_det (B u : F) : detF (expand B u)=D B^2*detF u := by
  simp only [detF,expand,Fintype.sum_bool,D,Det]; ring

private theorem coords_of_plane {H : Op} {P T E B : F} (p : BasisOf (Null H) P T)
    (d : D B≠0) {k : ℂ} (kn : k≠0) (vac : ∀ x y, P x y=k*expand B E x y) (dt : detF T≠0) :
    ∃ C, BasisOf (Null (inBasis B H)) E C ∧ detF C≠0 := by
  let C : F := fun x y => expand (adj B) T x y/(D B)^2
  have back : expand B C=T := by
    funext i j
    have eq : expand B C i j=expand B (expand (adj B) T) i j/(D B)^2 := by
      simp only [expand,Fintype.sum_bool,C]; ring
    rw [eq,expand_undo]; field_simp
  refine ⟨C,⟨?_,?_⟩,?_⟩
  · intro u; rw [null_expand,p.1]
    constructor
    · rintro ⟨s,t,h⟩
      refine ⟨s*k,t,?_⟩
      have e : u=(fun x y => (s*k)*E x y+t*C x y) := by
        apply expand_injective d
        funext i j; rw [expand_linear,back,h,vac]; ring
      exact fun i j => congrFun (congrFun e i) j
    · rintro ⟨s,t,h⟩
      refine ⟨s/k,t,?_⟩
      have e : u=(fun x y => s*E x y+t*C x y) := funext fun i => funext fun j => h i j
      intro i j; rw [e,expand_linear,back,vac]; field_simp; ring
  · intro s t h
    have zero : (fun x y => s*E x y+t*C x y)=(fun _ _ => (0 : ℂ)) :=
      funext fun x => funext fun y => h x y
    have old := p.2 (s/k) t (fun i j => by
      have z := expand_linear B E C s t i j; rw [zero,back] at z
      have zeroVal : expand B (fun _ _ => 0) i j=0 := by simp [expand]
      rw [zeroVal] at z
      rw [vac]; field_simp; linear_combination -k*z)
    exact ⟨(div_eq_zero_iff.mp old.1).resolve_right kn,old.2⟩
  · intro z; apply dt; rw [←back,expand_det,z,mul_zero]

private theorem unit_expand (B : F) (j x y : Bool) : expand B (unitF j) x y=B false x*B j y := by
  cases j <;> simp [expand,unitF,Product,basis,Fintype.sum_bool]

theorem regular_cutoff {H Vt : Op} {A B : F} (p : BasisOf (Null H) A B)
    (reg : ∃ u, Null H u ∧ detF u≠0) (h : FF 4 H Vt) : ∀ n, FF n H Vt := by
  obtain ⟨a,b,T,ha,hb,wt,dt⟩ := product_basis p reg
  have run (B : F) (j : Bool) (d : D B≠0) (k : ℂ) (kn : k≠0)
      (v : ∀ x y, Product a b x y=k*(B false x*B j y)) : ∀ n, FF n H Vt := by
    obtain ⟨C,wc,dc⟩ := coords_of_plane wt d kn (E := unitF j) (fun x y => by rw [unit_expand]; exact v x y) dt
    have init := (ff_basis B d H Vt).mp h
    exact fun n => (ff_basis B d H Vt).mpr (normalized wc dc init n)
  by_cases col : Det a b=0
  · obtain ⟨k,e⟩ := proportional ha col
    have kn : k≠0 := by obtain ⟨i,hi⟩ := hb; intro z; exact hi (by rw [e,z,zero_mul])
    obtain ⟨i,hi⟩ := ha
    let U : F := fun bit => if bit then basis (!i) else a
    have d : D U≠0 := by cases i <;> simpa [U,D,Det,basis] using hi
    apply run U false d k kn
    intro x y; simp only [Product,e,U,Bool.false_eq_true,if_false]; ring
  · let U : F := fun bit => if bit then b else a
    apply run U true col 1 one_ne_zero
    intro x y; simp [U,Product]

theorem plane_cutoff {H Vt : Op} {A B : F} (p : BasisOf (Null H) A B)
    (h : FF 4 H Vt) : ∀ n, FF n H Vt := by
  by_cases reg : ∃ u, Null H u ∧ detF u≠0
  · exact regular_cutoff p reg h
  · push_neg at reg
    obtain ⟨_,nz,h⟩ := h
    exact singular_plane_cutoff (by decide : 2≤4) _ _ p reg nz h

theorem either_plane {H Vt : Op}
    (shape : (∃ A B, BasisOf (Null H) A B) ∨ (∃ A B, BasisOf (Null Vt) A B))
    (h : FF 4 H Vt) : ∀ n, FF n H Vt := by
  rcases shape with ⟨_,_,p⟩ | ⟨_,_,p⟩
  · exact plane_cutoff p h
  · exact fun n => Axes.flipFF (plane_cutoff p (Axes.flipFF h) n)

#print axioms either_plane
end Square4.Plane
