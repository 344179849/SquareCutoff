import Low
import Mixed
noncomputable section
namespace Square4.MixedPhysical
open PairGrid RankTwo Distinct SnakeBridge Implication Low
open scoped BigOperators

def turnLabel (H : F) (a b : V) (i : Site) : F :=
  if i=15 then idF else if i=3 ∨ i=11 then squareForm (rev H) a b
  else if i=7 then squareForm H a b else label H (Product a b) i (i+1)

theorem product_patch (H : F) (a b : V) (inv : detF H≠0)
    (noa : pair H (perp a) (perp a)≠0) (nob : pair H (perp b) (perp b)≠0)
    (h : FF 4 (one H) (one (Product a b))) :
    ∃ v : Site → V, (∀ i, NZ (v i)) ∧ ∀ i j, Edge i j →
      pair (label H (Product a b) i j) (v i) (v j)=0 := by
  obtain ⟨ψ,nz,z⟩ := snake_input h
  have cornerR : detF (squareForm (rev H) a b)≠0 := by
    rw [det_square]; change -(pair (fun x y => H y x) _ _ *pair (fun x y => H y x) _ _)≠0
    rw [trans_pair H (perp a) (perp a),trans_pair H (perp b) (perp b)]; exact neg_ne_zero.mpr (mul_ne_zero noa nob)
  have cornerL : detF (squareForm H a b)≠0 := by
    rw [det_square]; exact neg_ne_zero.mpr (mul_ne_zero noa nob)
  have det (i) : detF (turnLabel H a b i)≠0 := by
    unfold turnLabel; split
    · simp [idF,detF]
    next ne =>
      split
      · exact cornerR
      next even =>
        split
        · exact cornerL
        next odd =>
          have row := (by decide : ∀ i : Site, i≠15 → ¬(i=3 ∨ i=11) → i≠7 →
            i.val/4=(i+1).val/4) i ne even odd
          unfold label; rw [if_pos row]; split
          · exact inv
          · simpa [detF,mul_comm] using inv
  have c3 : Z ψ (3 : Site) 4 (squareForm (rev H) a b) :=
    square (q := (2 : Site)) (v := (5 : Site)) (by decide) (by decide) (by decide) (by decide) (by decide)
      (reverse (by decide : (2 : Site)≠3) (z 2 3 (by decide))) (z 4 5 (by decide))
      (z 2 5 (by decide)) (z 3 4 (by decide))
  have c7 : Z ψ (7 : Site) 8 (squareForm H a b) :=
    square (q := (6 : Site)) (v := (9 : Site)) (by decide) (by decide) (by decide) (by decide) (by decide)
      (reverse (by decide : (6 : Site)≠7) (z 6 7 (by decide))) (z 8 9 (by decide))
      (z 6 9 (by decide)) (z 7 8 (by decide))
  have c11 : Z ψ (11 : Site) 12 (squareForm (rev H) a b) :=
    square (q := (10 : Site)) (v := (13 : Site)) (by decide) (by decide) (by decide) (by decide) (by decide)
      (reverse (by decide : (10 : Site)≠11) (z 10 11 (by decide))) (z 12 13 (by decide))
      (z 10 13 (by decide)) (z 11 12 (by decide))
  have path (i : Site) (hi : i.val<15) : Z ψ i (i+1) (turnLabel H a b i) := by
    have ne : i≠15 := by intro eq; subst i; contradiction
    unfold turnLabel; rw [if_neg ne]
    by_cases even : i=3 ∨ i=11
    · rw [if_pos even]; rcases even with rfl|rfl
      · exact c3
      · exact c11
    · rw [if_neg even]
      by_cases odd : i=7
      · subst i; exact c7
      · rw [if_neg odd]; exact z i (i+1) ((by decide : ∀ i : Site, i.val<15 → Edge i (i+1)) i hi)
  obtain ⟨G,gd,live,sw⟩ := path_symmetry (turnLabel H a b) det ψ
    (fun i hi => lift_test _ _ ((by decide : ∀ i : Site, i≠i+1) i) (path i hi)) nz
  exact product_of_symmetry H (Product a b) ψ
    (fun i j e => lift_test _ _ (Fin.ne_of_lt e.1) (z i j e)) G gd live sw

theorem ray_clause {a v : V} (na : NZ a) (nv : NZ v) :
    ray v=ray (perp a) ↔ dot a v=0 := by
  rw [ray_eq nv (perp_nz na)]
  have e : Det v (perp a)= -(dot a v) := by simp [Det,perp,dot,Fintype.sum_bool]; ring
  rw [e,neg_eq_zero]

theorem mixed (H : F) (a b : V) (inv : detF H≠0) (na : NZ a) (nb : NZ b)
    (h : FF 4 (one H) (one (Product a b))) : ∀ n, FF n (one H) (one (Product a b)) := by
  by_cases u : pair H (perp a) (perp a)=0
  · exact uniform _ _ (perp_nz na) u (by rw [factor_pair,perp_dot,zero_mul])
  by_cases w : pair H (perp b) (perp b)=0
  · exact uniform _ _ (perp_nz nb) w (by rw [factor_pair,perp_dot,mul_zero])
  obtain ⟨v,live,ok⟩ := product_patch H a b inv u w h
  let points := fun i j => ray (v (site i j))
  have horiz (i j : Nat) (hi : i<3) (hj : j<3) : points i (j+1)=action (tr H) (points i j) := by
    apply (next_ray inv (live _) (live _)).mpr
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
  have vert (i j : Nat) (hi : i<2) (hj : j<4) :
      points i j=ray (perp a) ∨ points (i+1) j=ray (perp b) := by
    have eq : pair (Product a b) (v (site i j)) (v (site (i+1) j))=0 := by
      interval_cases i <;> interval_cases j
      · exact ok (site 0 0) (site (0+1) 0) (by decide)
      · exact ok (site 0 1) (site (0+1) 1) (by decide)
      · exact ok (site 0 2) (site (0+1) 2) (by decide)
      · exact ok (site 0 3) (site (0+1) 3) (by decide)
      · exact ok (site 1 0) (site (1+1) 0) (by decide)
      · exact ok (site 1 1) (site (1+1) 1) (by decide)
      · exact ok (site 1 2) (site (1+1) 2) (by decide)
      · exact ok (site 1 3) (site (1+1) 3) (by decide)
    rw [factor_pair,mul_eq_zero] at eq
    exact eq.imp ((ray_clause na (live _)).mpr) ((ray_clause nb (live _)).mpr)
  have dn : detF (tr H)≠0 := tr_det H ▸ inv
  obtain ⟨g,hg⟩ := Mixed.extension (fun _ _ e => inj_action dn e) points horiz vert
  apply pure_grid (fun i j => rep (g i j)) (fun _ _ => rep_nz _)
  · intro i j; apply (one_pair _ _ _).mpr
    apply (next_ray inv (rep_nz _) (rep_nz _)).mp
    simpa only [ray_rep] using (hg i j).1
  · intro i j; apply (one_pair _ _ _).mpr
    rw [factor_pair,mul_eq_zero]
    exact ((hg i j).2).imp
      (fun e => (ray_clause na (rep_nz _)).mp ((ray_rep _).trans e))
      (fun e => (ray_clause nb (rep_nz _)).mp ((ray_rep _).trans e))

#print axioms product_patch
#print axioms mixed
end Square4.MixedPhysical
