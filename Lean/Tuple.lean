import Distinct
noncomputable section
namespace Square4.Distinct
open PairGrid RankTwo SnakeBridge
open scoped BigOperators

def bases (L R : F) (i : Site) := if i.val%2=0 then L else R
def mate (i : Site) : Site := if i.val%2=0 then i+1 else i-1

private theorem transported (ψ : KetN 16) (G : Site → F) (f : F) {i j : Site} (ij : i≠j)
    (h : ∀ τ, SnakeBridge.residual ψ (pull G i j f) i j τ=0) (σ : C) :
    (∑ x : Bool, ∑ y : Bool, f x y*change G ψ (replace σ i j x y))=0 :=
  (four_coordinates G ψ f i j ij σ).trans (lift_test ψ _ ij h _)

def delta (a b : Bool) : F := fun x y => if x=a ∧ y=b then 1 else 0

private theorem single (a b : Bool) (v : F) :
    (∑ x : Bool, ∑ y : Bool, delta a b x y*v x y)=v a b := by
  cases a <;> cases b <;> simp [delta,Fintype.sum_bool]

private theorem pull_single (G : Site → F) (i j : Site) (a b : Bool) :
    pull G i j (delta a b) = Product (G i a) (G j b) := by
  funext u v; cases a <;> cases b <;> simp [pull,delta,Product,Fintype.sum_bool]

private theorem diagonal {H : Op} {L R : F} (p : Plane H L R) {u : F} (hu : Null H u)
    {a b : Bool} (ne : a≠b) : (∑ x : Bool, ∑ y : Bool,
      Product (dual L a) (dual R b) x y*u x y)=0 := by
  obtain ⟨s,t,e⟩ := (p.1 _).mp hu
  calc
    _ = s*dot (dual L a) (L false)*dot (dual R b) (R false)+
        t*dot (dual L a) (L true)*dot (dual R b) (R true) := by
      simp only [Fintype.sum_bool,Product,dot,e]; ring
    _ = 0 := by cases a <;> cases b <;> simp_all [biorth]

private theorem matched {ψ : KetN 16} {H : Op} {L R : F} (p : Plane H L R)
    (h : ∀ i : Site, i.val%4<3 → K H ψ i (i+1)) :
    ∀ (σ : C), change (fun k => dual (bases L R k)) ψ σ≠0 → ∀ i, σ i=σ (mate i) := by
  let G := fun k => dual (bases L R k)
  have even (i : Site) (par : i.val%2=0) (σ : C) (nz : change G ψ σ≠0) :
      σ i=σ (i+1) := by
    by_contra ne
    have odd := (by decide : ∀ i : Site, i.val%2=0 → (i+1).val%2≠0) i par
    have bnd := (by decide : ∀ i : Site, i.val%2=0 → i.val%4<3) i par
    have ij := (by decide : ∀ i : Site, i≠i+1) i
    have ker (τ : C) : SnakeBridge.residual ψ (pull G i (i+1) (delta (σ i) (σ (i+1)))) i (i+1) τ=0 := by
      rw [pull_single]
      exact (by simpa only [G,bases,if_pos par,if_neg odd,Slice,SnakeBridge.residual] using
        diagonal p (h i bnd τ) ne)
    have z := transported ψ G _ ij ker σ
    rw [single] at z
    have eq : replace σ i (i+1) (σ i) (σ (i+1))=σ := by
      funext k; by_cases a : k=i <;> by_cases b : k=i+1 <;> simp_all [replace,Function.update]
    exact nz (eq ▸ z)
  intro σ hσ i
  by_cases par : i.val%2=0
  · simpa [mate,par] using even i par σ hσ
  have hp := (by decide : ∀ i : Site, i.val%2≠0 → (i-1).val%2=0) i par
  simpa [mate,par] using (even (i-1) hp σ hσ).symm

private theorem isolate {χ : KetN 16}
    (h : ∀ τ, χ τ≠0 → ∀ i, τ i=τ (mate i)) {σ : C} (nz : χ σ≠0)
    {i j : Site} (ij : i≠j) (mi : mate i≠j) (mj : mate j≠i) (x y : Bool) :
    χ (replace σ i j x y)=delta (σ i) (σ j) x y*χ σ := by
  have nofix := (by decide : ∀ i : Site, mate i≠i)
  by_cases both : x=σ i ∧ y=σ j
  · obtain ⟨rfl,rfl⟩ := both
    have eq : replace σ i j (σ i) (σ j)=σ := by
      simp [replace,Function.update_eq_self]
    simp [eq,delta]
  · rw [show delta (σ i) (σ j) x y=0 from if_neg both,zero_mul]
    by_contra live
    have f := h _ live i
    have g := h _ live j
    simp only [replace,Function.update_noteq ij,Function.update_same,
       Function.update_noteq mi,Function.update_noteq mj, Function.update_noteq (nofix i),
       Function.update_noteq (nofix j)] at f g
    exact both ⟨f.trans (h σ nz i).symm,g.trans (h σ nz j).symm⟩

-- The same σ is used on every tested edge.
theorem same_tuple {ψ : KetN 16} {H : Op} {L R : F} (p : Plane H L R)
    (hL : D L≠0) (hR : D R≠0) (nz : ∃ τ, ψ τ≠0)
    (h : ∀ i : Site, i.val%4<3 → K H ψ i (i+1)) :
    ∃ σ : C, (∀ i, σ i=σ (mate i)) ∧
    ∀ (A : Op) (i j : Site), i≠j → mate i≠j → mate j≠i → K A ψ i j →
      Null A (Product (bases L R i (σ i)) (bases L R j (σ j))) := by
  let B := bases L R
  let G := fun i => dual (B i)
  have dg (i) : Det (G i false) (G i true)≠0 := by
    change detF (dual (B i))≠0
    have eq (M : F) : detF (dual M)=D M := by simp [detF,dual,D,Det,adj]; ring
    rw [eq]; dsimp [B,bases]; split <;> assumption
  obtain ⟨σ,live⟩ := change_nonzero G dg ψ nz
  have normal := matched p h
  refine ⟨σ,normal σ live,?_⟩
  intro A i j ij mi mj ker r s
  let f := A r s
  let v := fun x y => pair f (B i x) (B j y)
  have und (a b) : pull G i j v a b=D (B i)*D (B j)*f a b := by
    cases a <;> cases b <;> simp only [G,v,pull,pair,dual,adj,D,Det,Fintype.sum_bool] <;> ring
  have old (τ : C) : SnakeBridge.residual ψ (pull G i j v) i j τ=0 := by
    have eq := ker τ r s
    change SnakeBridge.residual ψ f i j τ=0 at eq
    simp only [SnakeBridge.residual,und,Fintype.sum_bool] at *
    linear_combination D (B i)*D (B j)*eq
  have z := transported ψ G v ij old σ
  have pick := isolate normal live ij mi mj
  simp_rw [pick] at z
  have eq : v (σ i) (σ j)*change G ψ σ=0 := by
    cases hx : σ i <;> cases hy : σ j <;> simpa [Fintype.sum_bool,delta,hx,hy] using z
  simpa [v,pair,Product,B,mul_assoc] using (mul_eq_zero.mp eq).resolve_right live

#print axioms same_tuple
end Square4.Distinct
