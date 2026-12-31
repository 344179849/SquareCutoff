import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators

namespace Square4.PairGrid
open scoped BigOperators
abbrev V := Bool → ℂ
abbrev ConfigN (m : Nat) := Fin m → Bool
abbrev KetN (m : Nat) := ConfigN m → ℂ
variable {m : Nat}
local notation "S" => Fin m
local notation "Config" => ConfigN m
local notation "Ket" => KetN m
local notation "Test" => (Fin m → V)
def basis (b : Bool) : V := fun k => if k=b then 1 else 0
noncomputable def ev (ψ : Ket) (t : Test) : ℂ :=
  ∑ σ : Config, ψ σ * ∏ i : S, t i (σ i)

theorem ev_basis (ψ : Ket) (σ : Config) : ev ψ (fun i => basis (σ i)) = ψ σ := by
  classical
  unfold ev basis
  simp only [Fintype.prod_boole]
  simp_rw [← Function.funext_iff]
  simp

def Det (a b : V) := a false*b true-a true*b false

private theorem free (ψ : Ket) (t : Test) (i : S) {a b : V} (h : Det a b ≠ 0)
    (ha : ev ψ (Function.update t i a)=0) (hb : ev ψ (Function.update t i b)=0) :
    ev ψ t=0 := by
  classical
  let A := t i false*b true-t i true*b false
  let B := a false*t i true-a true*t i false
  have coeff (k : Bool) : Det a b*t i k=A*a k+B*b k := by
    cases k <;> dsimp [Det,A,B] <;> ring
  apply (mul_eq_zero.mp (show Det a b * ev ψ t = 0 from ?_)).resolve_left h
  calc
    _ = A * ev ψ (Function.update t i a) + B * ev ψ (Function.update t i b) := by
      unfold ev
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro σ _
      have split (u : Test) : (∏ k, u k (σ k)) =
          (∏ k ∈ Finset.univ.erase i, u k (σ k))*u i (σ i) :=
        (Finset.prod_erase_mul _ _ (Finset.mem_univ i)).symm
      have upd (w : V) : (∏ k, Function.update t i w k (σ k)) =
          (∏ k ∈ Finset.univ.erase i, t k (σ k))*w (σ i) := by
        rw [split, Function.update_same]
        congr 1
        apply Finset.prod_congr rfl
        intro j hj
        rw [Function.update_noteq (Finset.ne_of_mem_erase hj)]
      rw [upd,upd,split]
      linear_combination (ψ σ * ∏ k ∈ Finset.univ.erase i, t k (σ k)) * coeff (σ i)
    _ = 0 := by rw [ha,hb]; ring

def Forbid (ψ : Ket) (i : S) (a : V) (j : S) (b : V) :=
  ∀ t : Test, t i=a → t j=b → ev ψ t=0

-- Input with computational basis bras on all spectator sites.
def Local (ψ : Ket) (i : S) (a : V) (j : S) (b : V) :=
  ∀ σ : Config, ev ψ (Function.update (Function.update (fun k => basis (σ k)) i a) j b)=0

theorem liftLocal {ψ : Ket} {i j : S} {a b : V} (h : Local ψ i a j b) :
    Forbid ψ i a j b := by
  classical
  have aux (U : Finset S) : ∀ t : Test, t i=a → t j=b →
      (∀ k, k≠i → k≠j → k ∉ U → ∃ e, t k=basis e) → ev ψ t=0 := by
    induction U using Finset.induction_on with
    | empty =>
      intro t ti tj fixed
      let σ : Config := fun k => if H : ∃ e, t k=basis e then Classical.choose H else false
      convert h σ using 2
      funext k
      by_cases kj : k=j
      · subst k; simp [tj]
      by_cases ki : k=i
      · subst k; simp [kj,ti]
      have he := fixed k ki kj (by simp)
      simp only [Function.update_noteq kj, Function.update_noteq ki]
      simpa only [σ,dif_pos he] using Classical.choose_spec he
    | @insert k U _ ih =>
      intro t ti tj fixed
      by_cases ki : k=i
      · exact ih t ti tj (fun l li lj hU => fixed l li lj (by simp [ki,li,hU]))
      by_cases kj : k=j
      · exact ih t ti tj (fun l li lj hU => fixed l li lj (by simp [kj,lj,hU]))
      have step (e : Bool) : ev ψ (Function.update t k (basis e))=0 := by
        apply ih
        · simpa [Function.update_noteq (Ne.symm ki)] using ti
        · simpa [Function.update_noteq (Ne.symm kj)] using tj
        intro l li lj hU
        by_cases eq : l=k
        · subst l; exact ⟨e,Function.update_same ..⟩
        simpa [Function.update_noteq eq] using fixed l li lj (by simp [eq,hU])
      apply free ψ t k (a := basis false) (b := basis true) _ (step false) (step true)
      simp [Det,basis]
  intro t hi hj
  exact aux Finset.univ t hi hj (by simp)

private theorem rev {ψ : Ket} {i j a b} (h : Forbid ψ i a j b) : Forbid ψ j b i a :=
  fun t u v => h t v u

private theorem join {ψ : Ket} {i j k a b c d} (h : Forbid ψ i a j b) (g : Forbid ψ j c k d)
    (ij : i≠j) (kj : k≠j) (sep : Det b c ≠ 0) : Forbid ψ i a k d := by
  intro t ti tk
  apply free ψ t j sep
  · apply h <;> simp [Function.update_noteq ij,ti]
  · apply g <;> simp [Function.update_noteq kj,tk]

private theorem impossible {ψ : Ket} {i j a b c d}
    (ij : i≠j) (ac : Det a c≠0) (bd : Det b d≠0)
    (p : Forbid ψ i a j b) (q : Forbid ψ i a j d)
    (r : Forbid ψ i c j b) (s : Forbid ψ i c j d) : ∀ σ, ψ σ=0 := by
  intro σ
  rw [← ev_basis ψ σ]
  apply free _ _ i ac
  all_goals apply free _ _ j bd
  · apply p <;> simp [Function.update_noteq ij]
  · apply q <;> simp [Function.update_noteq ij]
  · apply r <;> simp [Function.update_noteq ij]
  · apply s <;> simp [Function.update_noteq ij]


def Patch (p : Fin 9 → S) (ψ : Ket) (a b c d : V) :=
  (∀ i : Fin 9, i.val%3<2 → Local ψ (p i) a (p (i+1)) b) ∧
  (∀ i : Fin 9, i.val<6 → Local ψ (p i) c (p (i+3)) d)

private theorem flip {a b : V} (h : Det a b≠0) : Det b a≠0 := by
  intro e; apply h; unfold Det at *; linear_combination -e

private theorem bad_ab {p : Fin 9 → S} (ip : Function.Injective p) {ψ : Ket} {a b c d : V} (h : Patch p ψ a b c d)
    (ac : Det a c≠0) (ad : Det a d≠0) (bc : Det b c≠0) (bd : Det b d≠0) (ab : Det a b≠0) : ∀ σ, ψ σ=0 := by
  have q0 : Forbid ψ (p 0) a (p 1) b := liftLocal (h.1 0 (by decide))
  have q1 : Forbid ψ (p 1) a (p 2) b := liftLocal (h.1 1 (by decide))
  have q2 : Forbid ψ (p 0) a (p 2) b := join q0 q1 (ip.ne (by decide)) (ip.ne (by decide)) (flip ab)
  have q3 : Forbid ψ (p 1) c (p 4) d := liftLocal (h.2 1 (by decide))
  have q4 : Forbid ψ (p 0) a (p 4) d := join q0 q3 (ip.ne (by decide)) (ip.ne (by decide)) bc
  have q5 : Forbid ψ (p 4) a (p 5) b := liftLocal (h.1 4 (by decide))
  have q6 : Forbid ψ (p 5) d (p 2) c := rev (liftLocal (h.2 2 (by decide)))
  have q7 : Forbid ψ (p 4) a (p 2) c := join q5 q6 (ip.ne (by decide)) (ip.ne (by decide)) bd
  have q8 : Forbid ψ (p 0) a (p 2) c := join q4 q7 (ip.ne (by decide)) (ip.ne (by decide)) (flip ad)
  have q9 : Forbid ψ (p 0) c (p 3) d := liftLocal (h.2 0 (by decide))
  have q10 : Forbid ψ (p 3) a (p 4) b := liftLocal (h.1 3 (by decide))
  have q11 : Forbid ψ (p 0) c (p 4) b := join q9 q10 (ip.ne (by decide)) (ip.ne (by decide)) (flip ad)
  have q12 : Forbid ψ (p 4) d (p 1) c := rev (liftLocal (h.2 1 (by decide)))
  have q13 : Forbid ψ (p 4) d (p 2) b := join q12 q1 (ip.ne (by decide)) (ip.ne (by decide)) (flip ac)
  have q14 : Forbid ψ (p 0) c (p 2) b := join q11 q13 (ip.ne (by decide)) (ip.ne (by decide)) bd
  have q15 : Forbid ψ (p 0) c (p 2) c := join q11 q7 (ip.ne (by decide)) (ip.ne (by decide)) (flip ab)
  exact impossible (ip.ne (by decide)) ac bc q2 q8 q14 q15

private theorem bad_cd {p : Fin 9 → S} (ip : Function.Injective p) {ψ : Ket} {a b c d : V} (h : Patch p ψ a b c d)
    (ac : Det a c≠0) (ad : Det a d≠0) (bc : Det b c≠0) (bd : Det b d≠0) (cd : Det c d≠0) : ∀ σ, ψ σ=0 := by
  have q0 : Forbid ψ (p 0) c (p 3) d := liftLocal (h.2 0 (by decide))
  have q1 : Forbid ψ (p 3) c (p 6) d := liftLocal (h.2 3 (by decide))
  have q2 : Forbid ψ (p 0) c (p 6) d := join q0 q1 (ip.ne (by decide)) (ip.ne (by decide)) (flip cd)
  have q3 : Forbid ψ (p 3) a (p 4) b := liftLocal (h.1 3 (by decide))
  have q4 : Forbid ψ (p 0) c (p 4) b := join q0 q3 (ip.ne (by decide)) (ip.ne (by decide)) (flip ad)
  have q5 : Forbid ψ (p 4) c (p 7) d := liftLocal (h.2 4 (by decide))
  have q6 : Forbid ψ (p 7) b (p 6) a := rev (liftLocal (h.1 6 (by decide)))
  have q7 : Forbid ψ (p 4) c (p 6) a := join q5 q6 (ip.ne (by decide)) (ip.ne (by decide)) (flip bd)
  have q8 : Forbid ψ (p 0) c (p 6) a := join q4 q7 (ip.ne (by decide)) (ip.ne (by decide)) bc
  have q9 : Forbid ψ (p 0) a (p 1) b := liftLocal (h.1 0 (by decide))
  have q10 : Forbid ψ (p 1) c (p 4) d := liftLocal (h.2 1 (by decide))
  have q11 : Forbid ψ (p 0) a (p 4) d := join q9 q10 (ip.ne (by decide)) (ip.ne (by decide)) bc
  have q12 : Forbid ψ (p 4) b (p 3) a := rev (liftLocal (h.1 3 (by decide)))
  have q13 : Forbid ψ (p 4) b (p 6) d := join q12 q1 (ip.ne (by decide)) (ip.ne (by decide)) ac
  have q14 : Forbid ψ (p 0) a (p 6) d := join q11 q13 (ip.ne (by decide)) (ip.ne (by decide)) (flip bd)
  have q15 : Forbid ψ (p 0) a (p 6) a := join q11 q7 (ip.ne (by decide)) (ip.ne (by decide)) (flip cd)
  exact impossible (ip.ne (by decide)) (flip ac) (flip ad) q2 q8 q14 q15


def NZ (v : V) := ∃ k, v k≠0
private theorem self (v : V) : Det v v=0 := by unfold Det; ring
private theorem sym {x y : V} (h : Det x y=0) : Det y x=0 := by
  unfold Det at *; linear_combination -h

def Tile (g : Nat → Nat → V) (a b c d : V) := ∀ i j,
  NZ (g i j) ∧ (Det a (g i j)=0 ∨ Det b (g i (j+1))=0) ∧
  (Det c (g i j)=0 ∨ Det d (g (i+1) j)=0)

theorem quantum_to_tile {p : Fin 9 → S} (ip : Function.Injective p) {ψ : Ket} {a b c d : V} (ha : NZ a) (hb : NZ b)
    (hc : NZ c) (h : Patch p ψ a b c d) (live : ∃ σ, ψ σ≠0) :
    ∃ g, Tile g a b c d := by
  classical
  by_cases ac : Det a c=0
  · exact ⟨fun _ _ => a, fun _ _ => ⟨ha,Or.inl (self a),Or.inl (sym ac)⟩⟩
  by_cases ad : Det a d=0
  · exact ⟨fun _ _ => a, fun _ _ => ⟨ha,Or.inl (self a),Or.inr (sym ad)⟩⟩
  by_cases bc : Det b c=0
  · exact ⟨fun _ _ => b, fun _ _ => ⟨hb,Or.inr (self b),Or.inl (sym bc)⟩⟩
  by_cases bd : Det b d=0
  · exact ⟨fun _ _ => b, fun _ _ => ⟨hb,Or.inr (self b),Or.inr (sym bd)⟩⟩
  obtain ⟨σ, nz⟩ := live
  have ab : Det a b=0 := by
    by_contra e
    exact nz (bad_ab ip h ac ad bc bd e σ)
  have cd : Det c d=0 := by
    by_contra e
    exact nz (bad_cd ip h ac ad bc bd e σ)
  refine ⟨fun i j => if (i+j)%2=0 then a else c, ?_⟩
  intro i j
  by_cases even : (i+j)%2=0
  · have odd : (i+1+j)%2≠0 := by omega
    simp [even,odd,ha,self,sym cd]
  · have odd : (i+(j+1))%2=0 := by omega
    simp [even,odd,hc,self,sym ab]

def perp (v : V) : V
  | false => v true
  | true => -v false

noncomputable def amplitude {n : Nat} (g : Nat → Nat → V) (σ : (Fin n × Fin n) → Bool) :=
  ∏ i : Fin n × Fin n, perp (g i.1.val i.2.val) (σ i)

noncomputable def evalN {I : Type} [DecidableEq I] [Fintype I] (ψ : (I → Bool) → ℂ) (t : I → V) :=
  ∑ σ : I → Bool, ψ σ * ∏ i : I, t i (σ i)

private theorem factor_eval {n : Nat} (g : Nat → Nat → V) (t : (Fin n × Fin n) → V) :
    evalN (amplitude g) t = ∏ i : Fin n × Fin n, Det (t i) (g i.1.val i.2.val) := by
  classical
  unfold evalN amplitude
  simp_rw [← Finset.prod_mul_distrib]
  have split := Finset.sum_prod_piFinset (Finset.univ : Finset Bool)
    (fun (i : Fin n × Fin n) k => perp (g i.1.val i.2.val) k * t i k)
  simp only [Fintype.piFinset_univ] at split
  rw [split]
  apply Finset.prod_congr rfl
  intro i _
  rw [Fintype.sum_bool]
  dsimp [perp,Det]
  ring

def LocalN {I : Type} [Fintype I] [DecidableEq I] (ψ : (I → Bool) → ℂ)
    (i : I) (a : V) (j : I) (b : V) := ∀ σ : I → Bool,
    evalN ψ (Function.update (Function.update (fun k => basis (σ k)) i a) j b)=0

def Grid (n : Nat) (a b c d : V) (ψ : ((Fin n × Fin n) → Bool) → ℂ) :=
  (∀ (i j k : Fin n), k.val=j.val+1 → LocalN ψ (i,j) a (i,k) b) ∧
  (∀ (i j k : Fin n), k.val=i.val+1 → LocalN ψ (i,j) c (k,j) d)

theorem tile_to_grid {a b c d : V} {g : Nat → Nat → V} (h : Tile g a b c d)
    (n : Nat) : (∃ σ, amplitude (n := n) g σ≠0) ∧ Grid n a b c d (amplitude g) := by
  classical
  constructor
  · have chooseBit (i : Fin n × Fin n) : ∃ k, perp (g i.1.val i.2.val) k≠0 := by
      obtain ⟨k,hk⟩ := (h i.1.val i.2.val).1
      cases k with
      | false => exact ⟨true,neg_ne_zero.mpr hk⟩
      | true => exact ⟨false,hk⟩
    exact ⟨fun i => Classical.choose (chooseBit i),
      Finset.prod_ne_zero_iff.mpr (fun i _ => Classical.choose_spec (chooseBit i))⟩
  constructor
  · intro i j k hk σ
    have ne : (i,j) ≠ (i,k) := by rintro e; have := congrArg (fun x : Fin n × Fin n => x.2.val) e; dsimp at this; omega
    rw [factor_eval]
    rcases (h i.val j.val).2.1 with e|e
    · apply Finset.prod_eq_zero (Finset.mem_univ (i,j))
      simpa [Function.update_noteq ne] using e
    · apply Finset.prod_eq_zero (Finset.mem_univ (i,k))
      simpa [hk] using e
  · intro i j k hk σ
    have ne : (i,j) ≠ (k,j) := by rintro e; have := congrArg (fun x : Fin n × Fin n => x.1.val) e; dsimp at this; omega
    rw [factor_eval]
    rcases (h i.val j.val).2.2 with e|e
    · apply Finset.prod_eq_zero (Finset.mem_univ (i,j))
      simpa [Function.update_noteq ne] using e
    · apply Finset.prod_eq_zero (Finset.mem_univ (k,j))
      simpa [hk] using e

-- Components of the unnormalised positive operator |f><f| with bra a ⊗ b.
def KilledN {I : Type} [DecidableEq I] [Fintype I] (ψ : (I → Bool) → ℂ)
    (i : I) (a : V) (j : I) (b : V) := ∀ (σ : I → Bool) (r s : Bool),
      star (a r*b s) * evalN ψ (Function.update (Function.update (fun k => basis (σ k)) i a) j b)=0

theorem outer_kernel {I : Type} [DecidableEq I] [Fintype I] {ψ : (I → Bool) → ℂ}
    {i j : I} {a b : V} (ha : NZ a) (hb : NZ b) :
    KilledN ψ i a j b ↔ LocalN ψ i a j b := by
  obtain ⟨r,hr⟩ := ha
  obtain ⟨s,hs⟩ := hb
  constructor
  · intro h σ
    exact (mul_eq_zero.mp (h σ r s)).resolve_left (by simpa using mul_ne_zero hr hs)
  · intro h σ u v
    rw [h σ,mul_zero]

def OperatorGrid (n : Nat) (a b c d : V) (ψ : ((Fin n × Fin n) → Bool) → ℂ) :=
  (∀ (i j k : Fin n), k.val=j.val+1 → KilledN ψ (i,j) a (i,k) b) ∧
  (∀ (i j k : Fin n), k.val=i.val+1 → KilledN ψ (i,j) c (k,j) d)


theorem patch_operator_cutoff {a b c d : V} (ha : NZ a) (hb : NZ b)
    (hc : NZ c) (hd : NZ d) {p : Fin 9 → S} (ip : Function.Injective p)
    {ψ : Ket} (nz : ∃ σ, ψ σ≠0)
    (H : ∀ i : Fin 9, i.val%3<2 → KilledN ψ (p i) a (p (i+1)) b)
    (Vt : ∀ i : Fin 9, i.val<6 → KilledN ψ (p i) c (p (i+3)) d) :
    ∀ n, ∃ Φ, (∃ σ, Φ σ≠0) ∧ OperatorGrid n a b c d Φ := by
  have h : Patch p ψ a b c d :=
    ⟨fun i e => (outer_kernel ha hb).mp (H i e),
     fun i e => (outer_kernel hc hd).mp (Vt i e)⟩
  obtain ⟨g,hg⟩ := quantum_to_tile ip ha hb hc h nz
  intro n
  obtain ⟨live,p₁,q⟩ := tile_to_grid hg n
  exact ⟨amplitude g,live,fun i j k e => (outer_kernel ha hb).mpr (p₁ i j k e),
    fun i j k e => (outer_kernel hc hd).mpr (q i j k e)⟩

def top (i : Fin 9) : Fin 16 := ⟨4*(i.val/3)+i.val%3,by omega⟩
theorem product_operator_cutoff {a b c d : V} (ha : NZ a) (hb : NZ b)
    (hc : NZ c) (hd : NZ d) {ψ : KetN 16} (nz : ∃ σ, ψ σ≠0)
    (H : ∀ i : Fin 16, i.val%4<3 → KilledN ψ i a (i+1) b)
    (Vt : ∀ i : Fin 16, i.val<12 → KilledN ψ i c (i+4) d) :
    ∀ n, ∃ Φ, (∃ σ, Φ σ≠0) ∧ OperatorGrid n a b c d Φ := by
  have ip : Function.Injective top := by decide
  apply patch_operator_cutoff ha hb hc hd ip nz
  · intro i hi
    have eq : ∀ i : Fin 9, i.val%3<2 → top (i+1)=top i+1 := by decide
    rw [eq i hi]
    exact H _ ((by decide : ∀ i : Fin 9, (top i).val%4<3) i)
  · intro i hi
    have eq : ∀ i : Fin 9, i.val<6 → top (i+3)=top i+4 := by decide
    rw [eq i hi]
    exact Vt _ ((by decide : ∀ i : Fin 9, (top i).val<12) i)

theorem three_operator_cutoff {a b c d : V} (ha : NZ a) (hb : NZ b)
    (hc : NZ c) (hd : NZ d) {ψ : KetN 9} (nz : ∃ σ, ψ σ≠0)
    (H : ∀ i : Fin 9, i.val%3<2 → KilledN ψ i a (i+1) b)
    (Vt : ∀ i : Fin 9, i.val<6 → KilledN ψ i c (i+3) d) :
    ∀ n, ∃ Φ, (∃ σ, Φ σ≠0) ∧ OperatorGrid n a b c d Φ :=
  patch_operator_cutoff ha hb hc hd Function.injective_id nz H Vt

#print axioms bad_ab
#print axioms bad_cd
#print axioms quantum_to_tile
#print axioms tile_to_grid
#print axioms outer_kernel
#print axioms patch_operator_cutoff
#print axioms product_operator_cutoff
#print axioms three_operator_cutoff

private def a₀ : V := basis false
private def c₀ : V := basis true
private def d₀ : V := fun _ => 1
private def block (i j : Nat) : V :=
  if i=0 then (if j=0 then a₀ else c₀) else (if j=0 then d₀ else a₀)

private theorem on_pair {n : Nat} (g : Nat → Nat → V) {i j : Fin n × Fin n}
    (ij : i≠j) {a b : V}
    (h : Det a (g i.1.val i.2.val)=0 ∨ Det b (g j.1.val j.2.val)=0) :
    LocalN (amplitude g) i a j b := by
  intro σ
  rw [factor_eval]
  cases h with
  | inl e => exact Finset.prod_eq_zero (Finset.mem_univ i) (by simpa [Function.update_noteq ij] using e)
  | inr e => exact Finset.prod_eq_zero (Finset.mem_univ j) (by simpa using e)

theorem two_passes :
    ∃ Φ, (∃ σ, Φ σ≠0) ∧ OperatorGrid 2 a₀ a₀ c₀ d₀ Φ := by
  classical
  have na : NZ a₀ := ⟨false,by simp [a₀,basis]⟩
  have nc : NZ c₀ := ⟨true,by simp [c₀,basis]⟩
  have nd : NZ d₀ := ⟨false,one_ne_zero⟩
  refine ⟨amplitude block,?_,?_,?_⟩
  · have sel (i : Fin 2 × Fin 2) : ∃ k, perp (block i.1.val i.2.val) k ≠ 0 := by
      by_cases x : i.1.val=0 <;> by_cases y : i.2.val=0
      · exact ⟨true,by simp [block,x,y,perp,a₀,basis]⟩
      · exact ⟨false,by simp [block,x,y,perp,c₀,basis]⟩
      · exact ⟨false,by simp [block,x,y,perp,d₀]⟩
      · exact ⟨true,by simp [block,x,y,perp,a₀,basis]⟩
    exact ⟨fun i => Classical.choose (sel i),Finset.prod_ne_zero_iff.mpr
      (fun i _ => Classical.choose_spec (sel i))⟩
  · intro i j k hk
    apply (outer_kernel na na).mpr
    apply on_pair block
    · intro e; have := congrArg (fun p : Fin 2 × Fin 2 => p.2.val) e; dsimp at this; omega
    have hj : j.val=0 := by omega
    have hk' : k.val≠0 := by omega
    by_cases x : i.val=0 <;> simp [block,x,hj,hk',self]
  · intro i j k hk
    apply (outer_kernel nc nd).mpr
    apply on_pair block
    · intro e; have := congrArg (fun p : Fin 2 × Fin 2 => p.1.val) e; dsimp at this; omega
    have hi : i.val=0 := by omega
    have hk' : k.val≠0 := by omega
    by_cases x : j.val=0 <;> simp [block,x,hi,hk',self]

theorem three_fails (ψ : KetN 9)
    (H : ∀ i : Fin 9, i.val%3<2 → KilledN ψ i a₀ (i+1) a₀)
    (T : ∀ i : Fin 9, i.val<6 → KilledN ψ i c₀ (i+3) d₀) : ∀ σ, ψ σ=0 := by
  have na : NZ a₀ := ⟨false,by simp [a₀,basis]⟩
  have nc : NZ c₀ := ⟨true,by simp [c₀,basis]⟩
  have nd : NZ d₀ := ⟨false,one_ne_zero⟩
  have h : Patch id ψ a₀ a₀ c₀ d₀ :=
    ⟨fun i e => (outer_kernel na na).mp (H i e),fun i e => (outer_kernel nc nd).mp (T i e)⟩
  apply bad_cd Function.injective_id h <;> simp [Det,a₀,c₀,d₀,basis]

#print axioms two_passes
#print axioms three_fails

noncomputable def change (G : S → Bool → V) (ψ : Ket) (σ : Config) :=
  ev ψ (fun i => G i (σ i))

theorem change_covariant (G : S → Bool → V) (ψ : Ket) (t : Test) :
    ev (change G ψ) t = ev ψ (fun i k => ∑ b : Bool, G i b k*t i b) := by
  classical
  unfold ev change
  simp only [ev,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro σ _
  have fac := Finset.sum_prod_piFinset (Finset.univ : Finset Bool)
    (fun i k => G i k (σ i)*t i k)
  simp only [Fintype.piFinset_univ] at fac
  rw [← fac,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro τ _
  rw [Finset.prod_mul_distrib,mul_assoc]

theorem change_nonzero (G : S → Bool → V) (inv : ∀ i, Det (G i false) (G i true)≠0)
    (ψ : Ket) (live : ∃ σ, ψ σ≠0) : ∃ σ, change G ψ σ≠0 := by
  classical
  by_contra! dead
  have all (U : Finset S) : ∀ t : Test, (∀ k, k ∉ U → ∃ b, t k=G k b) → ev ψ t=0 := by
    induction U using Finset.induction_on with
    | empty =>
      intro t ht
      have select (k : S) : ∃ b, t k=G k b := ht k (by simp)
      let σ : Config := fun k => Classical.choose (select k)
      have eq : t=fun i => G i (σ i) := funext fun i => Classical.choose_spec (select i)
      exact eq ▸ dead σ
    | @insert k U _ ih =>
      intro t ht
      have z (b : Bool) : ev ψ (Function.update t k (G k b))=0 := by
        apply ih
        intro i hi
        by_cases e : i=k
        · subst i; exact ⟨b,Function.update_same ..⟩
        simpa [Function.update_noteq e] using ht i (by simp [hi,e])
      exact free ψ t k (inv k) (z false) (z true)
  obtain ⟨σ,hσ⟩ := live
  apply hσ
  rw [← ev_basis ψ σ]
  exact all Finset.univ _ (by simp)

#print axioms change_covariant
#print axioms change_nonzero
end Square4.PairGrid
