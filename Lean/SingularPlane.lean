import RankTwo
noncomputable section
namespace Square4.RankTwo
open SnakeBridge PairGrid

def mirror {n} (p : Fin n × Fin n) := (p.1,p.2.rev)
def flipOp (H : Op) : Op := fun r s x y => H r s y x
private theorem flip_null (H : Op) (u : F) :
    Null (flipOp H) u ↔ Null H (fun x y => u y x) := by
  simp only [Null,flipOp,Fintype.sum_bool,add_comm,add_left_comm,add_assoc]

private theorem undo_mirror {n} (p : Fin n × Fin n) : mirror (mirror p)=p := by simp [mirror]

private theorem reflected {n : Nat} {H Vt : Op} {ψ : ((Fin n × Fin n) → Bool) → ℂ}
    (h : Grid n H Vt ψ) : Grid n (flipOp H) Vt (fun σ => ψ (fun p => σ (mirror p))) := by
  have cov (σ : (Fin n × Fin n) → Bool) (p q : Fin n × Fin n) (x y : Bool) :
      (fun i => put σ p q x y (mirror i)) =
      put (fun i => σ (mirror i)) (mirror p) (mirror q) x y := by
    funext i
    have eq (r : Fin n × Fin n) : mirror i=r ↔ i=mirror r :=
      ⟨fun e => (undo_mirror i).symm.trans (congrArg mirror e),fun e => e ▸ undo_mirror r⟩
    simp [put,Function.update,eq]
  constructor
  · intro i j k hk σ
    apply (flip_null _ _).mpr
    have revStep : j.rev.val=k.rev.val+1 := by simp [Fin.rev]; omega
    have old := h.1 i k.rev j.rev revStep (fun p => σ (mirror p))
    have ne : (i,j.rev)≠(i,k.rev) := by intro e; have := congrArg (fun p : Fin n × Fin n => p.2.val) e; dsimp at this; omega
    have swap (x y : Bool) : put (fun p => σ (mirror p)) (mirror (i,j)) (mirror (i,k)) y x =
        put (fun p => σ (mirror p)) (i,k.rev) (i,j.rev) x y := by
      funext l
      by_cases e : l=(i,j.rev) <;> by_cases f : l=(i,k.rev) <;> simp_all [mirror,put,Function.update]
    simpa only [Slice,cov,swap] using old
  · intro i j k hk σ
    have old := h.2 i j.rev k hk (fun p => σ (mirror p))
    change Null Vt (fun x y => ψ (fun p => put σ (i,j) (k,j) x y (mirror p)))
    simp_rw [cov]
    exact old

theorem fixed_right_cutoff {n : Nat} (hn : 2≤n) {H Vt : Op} {a : V} (na : NZ a)
    (form : ∀ u, Null H u ↔ ∃ v : V, ∀ x y, u x y=v x*a y)
    {ψ : ((Fin n × Fin n) → Bool) → ℂ} (nz : ∃ σ, ψ σ≠0) (h : Grid n H Vt ψ) :
    ∀ m, ∃ Φ, (∃ σ, Φ σ≠0) ∧ Grid m H Vt Φ := by
  have form' (u : F) : Null (flipOp H) u ↔ ∃ v : V, ∀ x y, u x y=a x*v y := by
    rw [flip_null,form]
    exact ⟨fun ⟨v,h⟩ => ⟨v,fun x y => (h y x).trans (mul_comm _ _)⟩,
      fun ⟨v,h⟩ => ⟨v,fun x y => (h y x).trans (mul_comm _ _)⟩⟩
  have live : ∃ σ : (Fin n × Fin n) → Bool, ψ (fun p => σ (mirror p))≠0 := by
    obtain ⟨t,ht⟩ := nz
    exact ⟨fun p => t (mirror p),by simpa only [undo_mirror] using ht⟩
  intro m
  obtain ⟨Φ,⟨t,ht⟩,valid⟩ := fixed_left_cutoff (H := flipOp H) (Vt := Vt) (ψ := fun σ => ψ (fun p => σ (mirror p))) hn na form' live (reflected h) m
  exact ⟨fun σ => Φ (fun p => σ (mirror p)),⟨fun p => t (mirror p),by simpa only [undo_mirror] using ht⟩,reflected valid⟩

def Product (u v : V) : F := fun i j => u i*v j

-- Coordinate version of an ordered basis of the nullspace.
def BasisOf (W : F → Prop) (A B : F) :=
  (∀ u, W u ↔ ∃ s t : ℂ, ∀ i j, u i j=s*A i j+t*B i j) ∧
  (∀ s t : ℂ, (∀ i j, s*A i j+t*B i j=0) → s=0 ∧ t=0)

theorem factor_matrix (A : F) (h : detF A=0) : ∃ u v, A=Product u v := by
  obtain ⟨p,q,r,s,e⟩ := Pencil.factor (x := ⟨A false false,A false true,A true false,A true true⟩) h
  refine ⟨fun b => if b then q else p,fun b => if b then s else r,?_⟩
  funext i j; cases i <;> cases j
  · exact congrArg Pencil.M.a e
  · exact congrArg Pencil.M.b e
  · exact congrArg Pencil.M.c e
  · exact congrArg Pencil.M.d e

theorem proportional {u v : V} (hu : NZ u) (h : Det u v=0) :
    ∃ k : ℂ, ∀ i, v i=k*u i := by
  unfold Det at h
  obtain ⟨p,hp⟩ := hu
  cases p with
  | false =>
    refine ⟨v false/u false,?_⟩
    intro i; cases i <;> field_simp <;> linear_combination h
  | true =>
    refine ⟨v true/u true,?_⟩
    intro i; cases i <;> field_simp <;> linear_combination -h

theorem generate {u v : V} (h : Det u v≠0) (w : V) :
    ∃ s t : ℂ, ∀ i, w i=s*u i+t*v i := by
  refine ⟨Det w v / Det u v,Det u w / Det u v,?_⟩
  intro i; cases i <;> field_simp [h] <;> unfold Det <;> ring

private theorem common_left {W : F → Prop} {u v x y : V}
    (hw : BasisOf W (Product u v) (Product x y)) (hu : NZ u) (hv : NZ v) (hx : NZ x)
    (h : Det u x=0) : ∀ f, W f ↔ ∃ z : V, ∀ i j, f i j=u i*z j := by
  obtain ⟨k,hk⟩ := proportional hu h
  have kn : k≠0 := by
    obtain ⟨i,ne⟩ := hx
    intro e; exact ne (by rw [hk,e,zero_mul])
  have ind : Det v y≠0 := by
    intro d
    obtain ⟨l,hl⟩ := proportional hv d
    have q := hw.2 (-(k*l)) 1 (fun i j => by simp only [Product,hk,hl]; ring)
    exact one_ne_zero q.2
  intro f
  rw [hw.1]
  constructor
  · rintro ⟨s,t,e⟩
    exact ⟨fun j => s*v j+t*k*y j,fun i j => by rw [e]; unfold Product; rw [hk]; ring⟩
  · rintro ⟨z,e⟩
    obtain ⟨s,t,coeff⟩ := generate ind z
    refine ⟨s,t/k,fun i j => ?_⟩
    rw [e,coeff]; unfold Product; rw [hk]; field_simp; ring

theorem singular_plane_cutoff {n : Nat} (hn : 2≤n) {H Vt : Op} (A B : F)
    (plane : BasisOf (Null H) A B) (sing : ∀ u, Null H u → detF u=0)
    {ψ : ((Fin n × Fin n) → Bool) → ℂ} (nz : ∃ σ, ψ σ≠0) (h : Grid n H Vt ψ) :
    ∀ m, ∃ Φ, (∃ σ, Φ σ≠0) ∧ Grid m H Vt Φ := by
  have ha := sing A ((plane.1 _).mpr ⟨1,0,fun i j => by simp⟩)
  have hb := sing B ((plane.1 _).mpr ⟨0,1,fun i j => by simp⟩)
  obtain ⟨u,v,rfl⟩ := factor_matrix A ha
  obtain ⟨x,y,rfl⟩ := factor_matrix B hb
  have hu : NZ u := by
    by_contra! e; simp only [NZ,not_exists,not_not] at e
    exact one_ne_zero (plane.2 1 0 (fun i j => by simp [Product,e])).1
  have hv : NZ v := by
    by_contra! e; simp only [NZ,not_exists,not_not] at e
    exact one_ne_zero (plane.2 1 0 (fun i j => by simp [Product,e])).1
  have hx : NZ x := by
    by_contra! e; simp only [NZ,not_exists,not_not] at e
    exact one_ne_zero (plane.2 0 1 (fun i j => by simp [Product,e])).2
  have hy : NZ y := by
    by_contra! e; simp only [NZ,not_exists,not_not] at e
    exact one_ne_zero (plane.2 0 1 (fun i j => by simp [Product,e])).2
  have sm := sing (fun i j => u i*v j+x i*y j)
    ((plane.1 _).mpr ⟨1,1,fun i j => by simp [Product]⟩)
  have both : Det u x*Det v y=0 := by unfold Det; unfold detF at sm; linear_combination sm
  rcases mul_eq_zero.mp both with left|right
  · exact fixed_left_cutoff hn hu (common_left plane hu hv hx left) nz h
  · let W := fun f : F => Null H (fun i j => f j i)
    have flip : BasisOf W (Product v u) (Product y x) := by
      constructor
      · intro f
        exact (plane.1 _).trans ⟨fun ⟨s,t,e⟩ => ⟨s,t,fun i j => by simpa [Product,mul_comm] using e j i⟩,
          fun ⟨s,t,e⟩ => ⟨s,t,fun i j => by simpa [Product,mul_comm] using e j i⟩⟩
      · exact fun s t e => plane.2 s t (fun i j => by simpa [Product,mul_comm] using e j i)
    have ff := common_left flip hv hu hy right
    apply fixed_right_cutoff hn hv _ nz h
    intro f
    exact (ff (fun i j => f j i)).trans ⟨fun ⟨z,e⟩ => ⟨z,fun i j => (e j i).trans (mul_comm _ _)⟩,
      fun ⟨z,e⟩ => ⟨z,fun i j => (e j i).trans (mul_comm _ _)⟩⟩

#print axioms singular_plane_cutoff
#print axioms fixed_right_cutoff
end Square4.RankTwo
