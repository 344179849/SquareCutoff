import PairGrid
import Pencil
import Snake

namespace Square4.SnakeBridge
open PairGrid
open scoped BigOperators
abbrev F := Bool → Bool → ℂ
abbrev C := ConfigN 16
abbrev Site := Fin 16

section
variable {nSites : Nat}
def replace {A : Type} (t : (Fin nSites) → A) (i j : (Fin nSites)) (x y : A) :=
  Function.update (Function.update t i x) j y

noncomputable def test (ψ : KetN nSites) (f : F) (i j : (Fin nSites)) (t : (Fin nSites) → V) :=
  ∑ σ : (ConfigN nSites), ψ σ * f (σ i) (σ j) * ∏ k ∈ (Finset.univ.erase j).erase i, t k (σ k)

noncomputable def pull (G : (Fin nSites) → F) (i j : (Fin nSites)) (f : F) (a b : Bool) :=
  ∑ x : Bool, ∑ y : Bool, f x y * G i x a * G j y b

private theorem split (T : (Fin nSites) → V) (i j : (Fin nSites)) (ij : i≠j) (σ : (ConfigN nSites)) :
    (∏ k, T k (σ k)) =
      ((∏ k ∈ (Finset.univ.erase j).erase i, T k (σ k))*T i (σ i))*T j (σ j) := by
  rw [Finset.prod_erase_mul _ _ (Finset.mem_erase.mpr ⟨ij,Finset.mem_univ _⟩),
      Finset.prod_erase_mul _ _ (Finset.mem_univ j)]

theorem four_coordinates (G : (Fin nSites) → F) (ψ : KetN nSites) (f : F) (i j : (Fin nSites))
    (ij : i≠j) (σ : (ConfigN nSites)) :
    (∑ x : Bool, ∑ y : Bool, f x y * change G ψ (replace σ i j x y)) =
    test ψ (pull G i j f) i j (fun k => G k (σ k)) := by
  classical
  unfold change ev
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  -- Exchange the two-bit sum and the sum over all original configurations.
  simp_rw [show ∀ y : Bool,
    (∑ x : Bool, ∑ τ : (ConfigN nSites), f x y * (ψ τ * ∏ k, G k (replace σ i j x y k) (τ k))) =
    ∑ τ : (ConfigN nSites), ∑ x : Bool, f x y * (ψ τ * ∏ k, G k (replace σ i j x y k) (τ k))
    from fun _ => Finset.sum_comm]
  rw [Finset.sum_comm]
  unfold test
  apply Finset.sum_congr rfl
  intro τ _
  let R := ∏ k ∈ (Finset.univ.erase j).erase i, G k (σ k) (τ k)
  have prod (x y : Bool) :
      (∏ k, G k (replace σ i j x y k) (τ k)) = R*G i x (τ i)*G j y (τ j) := by
    rw [split (fun k => G k (replace σ i j x y k)) i j ij τ]
    simp only [replace, Function.update_same, Function.update_noteq ij]
    congr 2
    apply Finset.prod_congr rfl
    intro k hk
    have ki := Finset.ne_of_mem_erase hk
    have kj := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)
    rw [Function.update_noteq kj,Function.update_noteq ki]
  simp_rw [prod]
  change _ = ψ τ * pull G i j f (τ i) (τ j) * R
  simp only [pull,Fintype.sum_bool]
  ring

end

def eps : F
  | false,true => 1
  | true,false => -1
  | _,_ => 0

theorem exchange_of_kernel (G : Site → F) (ψ : KetN 16) (i j : Site) (ij : i≠j)
    (old : ∀ t, test ψ (pull G i j eps) i j t=0) (σ : C) :
    change G ψ (replace σ i j false true) = change G ψ (replace σ i j true false) := by
  have h := (four_coordinates G ψ eps i j ij σ).trans (old _)
  simp [eps,Fintype.sum_bool] at h
  linear_combination h

def col (i : Site) := if i.val/4%2=0 then i.val%4 else 3-i.val%4
def Edge (i j : Site) : Prop :=
  i.val<j.val ∧ ((i.val/4=j.val/4 ∧ j.val=i.val+1) ∨
    (j.val/4=i.val/4+1 ∧ col i=col j))
instance (i j : Site) : Decidable (Edge i j) := by unfold Edge; infer_instance

def label (H Vt : F) (i j : Site) : F :=
  if i.val/4=j.val/4 then (if i.val/4%2=0 then H else fun a b => H b a) else Vt

def detF (f : F) := f false false*f true true - f false true*f true false
def idF : F := fun i j => if i=j then 1 else 0
def next (l f : F) : F := fun i b =>
  if i then l true true*f false b - l true false*f true b
  else l false true*f false b - l false false*f true b

-- With l rows as testing bras, lᵀ ε r = det(l) f.
private theorem step (l f : F) :
    detF (next l f)=detF l * detF f ∧
    ∀ a b, (∑ x : Bool, ∑ y : Bool, eps x y*l x a*next l f y b)=detF l*f a b := by
  constructor
  · simp [next,detF]; ring
  · intro a b; cases a <;> cases b <;> simp [next,eps,detF,Fintype.sum_bool] <;> ring

def pos (n : Nat) : Site := ⟨n%16,Nat.mod_lt _ (by decide)⟩
noncomputable def pathBasis (labels : Site → F) : Nat → F
  | 0 => idF
  | n+1 => next (pathBasis labels n) (labels (pos n))

def Allowed (H Vt : F) (ψ : KetN 16) :=
  ∀ i j, Edge i j → ∀ t, test ψ (label H Vt i j) i j t=0

theorem path_symmetry (labels : Site → F) (ln : ∀ i, detF (labels i)≠0)
    (ψ : KetN 16) (hψ : ∀ i : Site, i.val<15 → ∀ t, test ψ (labels i) i (i+1) t=0)
    (nz : ∃ σ, ψ σ≠0) :
    ∃ G : Site → F, (∀ i, detF (G i)≠0) ∧ (∃ σ, change G ψ σ≠0) ∧
      ∀ (i : Site), i.val<15 → ∀ σ,
        change G ψ (replace σ i (i+1) false true)=change G ψ (replace σ i (i+1) true false) := by
  let G : Site → F := fun i => pathBasis labels i.val
  have dn (n : Nat) : detF (pathBasis labels n)≠0 := by
    induction n with
    | zero => simp [pathBasis,idF,detF]
    | succ n ih => exact (step _ _).1 ▸ mul_ne_zero ih (ln _)
  refine ⟨G,fun i => dn i.val,change_nonzero G (fun i => dn i.val) ψ nz,?_⟩
  intro i hi σ
  have ij : i≠i+1 := (by decide : ∀ i : Site, i≠i+1) i
  have su : (i+1).val=i.val+1 := (by decide : ∀ i : Site, i.val<15 → (i+1).val=i.val+1) i hi
  have pi : pos i.val=i := (by decide : ∀ i : Site, pos i.val=i) i
  have gnext : G (i+1)=next (G i) (labels i) := by
    dsimp [G]; rw [su,pathBasis,pi]
  apply exchange_of_kernel _ _ _ _ ij _ σ
  intro t
  have eq (a b : Bool) : pull G i (i+1) eps a b =
      detF (G i)*labels i a b := by
    unfold pull; rw [gnext]; exact (step _ _).2 a b
  calc
    _ = detF (G i)*test ψ (labels i) i (i+1) t := by
      unfold test; rw [Finset.mul_sum]; apply Finset.sum_congr rfl
      intro τ _; rw [eq]; ring
    _ = 0 := by rw [hψ _ hi t,mul_zero]

theorem actual_path (H Vt : F) (hH : detF H≠0) (hV : detF Vt≠0)
    (ψ : KetN 16) (hψ : Allowed H Vt ψ) (nz : ∃ σ, ψ σ≠0) :
    ∃ G : Site → F, (∀ i, detF (G i)≠0) ∧ (∃ σ, change G ψ σ≠0) ∧
      ∀ (i : Site), i.val<15 → ∀ σ,
        change G ψ (replace σ i (i+1) false true)=change G ψ (replace σ i (i+1) true false) := by
  apply path_symmetry (fun i => label H Vt i (i+1)) _ ψ _ nz
  · intro i; change detF (label H Vt i (i+1))≠0; unfold label; split
    · split
      · exact hH
      · simpa [detF,mul_comm] using hH
    · exact hV
  · intro i hi; exact hψ i (i+1) ((by decide : ∀ i : Site, i.val<15 → Edge i (i+1)) i hi)

#print axioms actual_path
#print axioms four_coordinates
#print axioms exchange_of_kernel
end Square4.SnakeBridge
