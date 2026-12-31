import SnakeBridge
import Mathlib.Data.List.GetD
import Mathlib.Data.List.OfFn

namespace Square4.SnakeBridge
open PairGrid
def config (l : List Bool) : C := fun i => l.getD i.val false
def wt (σ : C) := (List.ofFn σ).count true

private theorem cfg_word (σ : C) : config (List.ofFn σ)=σ := by
  funext i
  unfold config
  rw [List.getD_eq_get _ _ (by simp), List.get_ofFn]
  rfl

private theorem splice (p q : List Bool) (x y : Bool) (hi : p.length<15) :
    config (p++x::y::q) =
      replace (config (p++false::false::q)) (pos p.length) (pos p.length+1) x y := by
  have hp : (pos p.length).val=p.length := Nat.mod_eq_of_lt (by omega)
  have hj : (pos p.length+1).val=p.length+1 := by
    change ((pos p.length).val+1)%16 = _
    rw [hp,Nat.mod_eq_of_lt (by omega)]
  funext k
  by_cases ki : k=pos p.length
  · have kn : k≠pos p.length+1 := by intro e; have := congrArg Fin.val (ki.symm.trans e); omega
    simp only [replace,Function.update_noteq kn,ki,Function.update_same,config,hp]
    rw [List.getD_append_right _ _ _ _ (by omega), Nat.sub_self]
    rw [ki,Function.update_same]; rfl
  by_cases kj : k=pos p.length+1
  · simp only [replace,kj,Function.update_same,config,hj]
    rw [List.getD_append_right _ _ _ _ (by omega),show p.length+1-p.length=1 by omega]
    rw [kj,Function.update_same]; rfl
  simp only [replace,Function.update_noteq ki,Function.update_noteq kj,config]
  by_cases lt : k.val<p.length
  · rw [List.getD_append _ _ _ _ lt,List.getD_append _ _ _ _ lt]
  have t : p.length≤k.val := by omega
  rw [List.getD_append_right _ _ _ _ t,List.getD_append_right _ _ _ _ t]
  have neq₁ : k.val≠p.length := fun e => ki (Fin.ext (e.trans hp.symm))
  have neq₂ : k.val≠p.length+1 := fun e => kj (Fin.ext (e.trans hj.symm))
  have e : k.val-p.length=(k.val-p.length-2)+2 := by omega
  rw [e]
  rfl

theorem weights (χ : KetN 16)
    (swap : ∀ i : Site, i.val<15 → ∀ σ, χ (replace σ i (i+1) false true)=
       χ (replace σ i (i+1) true false)) :
    ∃ f : Nat → ℂ, ∀ σ, χ σ=f (wt σ) := by
  let f := fun n => χ (config (Square4.Snake.word n))
  refine ⟨f,?_⟩
  intro σ
  have h := Square4.Snake.by_weight (fun l => χ (config l)) (fun p x y q hlen => by
    have hi : p.length<15 := by simp at hlen; omega
    change χ (config (p++x::y::q))=χ (config (p++y::x::q))
    rw [splice p q x y hi,splice p q y x hi]
    have hs := swap (pos p.length) (by dsimp [pos]; omega) (config (p++false::false::q))
    cases x <;> cases y <;> first | rfl | exact hs | exact hs.symm) (List.ofFn σ) (by simp)
  simpa only [cfg_word] using h

def spectator (i j : Site) (n : Fin 15) : C := fun k =>
  decide (k≠i ∧ k≠j ∧ k.val-(if i.val<k.val then 1 else 0)-(if j.val<k.val then 1 else 0)<n.val)

def bitN (b : Bool) : Nat := if b then 1 else 0
set_option maxRecDepth 30000 in
set_option maxHeartbeats 20000000 in
theorem spectator_weight : ∀ i j : Site, Edge i j → ∀ (n : Fin 15) (x y : Bool),
    wt (replace (spectator i j n) i j x y)=n.val+bitN x+bitN y := by decide

#print axioms spectator_weight
#print axioms weights
end Square4.SnakeBridge
