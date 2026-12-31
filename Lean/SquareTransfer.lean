import Projective
namespace Square4.Projective
-- Coordinates are row, column. Only edges of the open 4 by 4 are assumed.
theorem square_extension {A : Type} {H V : A → A} (u : Nat → Nat → A)
    (eh : ∀ i j, i<4 → j<3 → u i (j+1) = H (u i j))
    (ev : ∀ i j, i<3 → j<4 → u (i+1) j = V (u i j))
    (ih : ∀ a b, H a = H b → a=b) (iv : ∀ a b, V a = V b → a=b)
    (dichotomy : (∀ y, H (V y) = V (H y)) ∨
      (∀ a b z, H (V a) = V (H a) → H (V b) = V (H b) →
       H (V z) = V (H z) → b ≠ a → z=a ∨ z=b)) :
    ∃ g : Nat → Nat → A, ∀ i j,
      g i (j+1) = H (g i j) ∧ g (i+1) j = V (g i j) := by
  cases dichotomy with
  | inl comm =>
    exact tile (H := H) (V := V) (S := fun _ => True) (x := u 0 0) trivial
      (fun _ _ => trivial) (fun _ _ => trivial) (fun y _ => comm y)
  | inr two =>
    let S := fun y => H (V y) = V (H y)
    have cell (i j : Nat) (hi : i<3) (hj : j<3) : S (u i j) := by
      dsimp [S]
      rw [← ev i j hi (by omega), ← eh (i+1) j (by omega) hj,
          ← eh i j (by omega) hj, ← ev i (j+1) hi (by omega)]
    apply two_point_tile (x := u 0 0) (S := S) ih iv two
    · exact cell 0 0 (by decide) (by decide)
    · rw [← eh 0 0 (by decide) (by decide)]
      exact cell 0 1 (by decide) (by decide)
    · rw [← eh 0 0 (by decide) (by decide), ← eh 0 1 (by decide) (by decide)]
      exact cell 0 2 (by decide) (by decide)
    · rw [← ev 0 0 (by decide) (by decide)]
      exact cell 1 0 (by decide) (by decide)
    · rw [← ev 0 0 (by decide) (by decide), ← ev 1 0 (by decide) (by decide)]
      exact cell 2 0 (by decide) (by decide)
    · exact fun _ h => h
#print axioms square_extension
end Square4.Projective
