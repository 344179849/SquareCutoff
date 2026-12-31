import Lean
namespace Square4.Product
abbrev Block (A : Type) := Bool → Bool → A
def Valid {A : Type} (a b c d : A) (t : Block A) :=
  ∀ i j, (t i j = a ∨ t i (!j) = b) ∧ (t i j = c ∨ t (!i) j = d)

def parity : Nat → Bool
  | 0 => false
  | n+1 => !(parity n)

theorem extend {A : Type} {a b c d : A} {t : Block A} (h : Valid a b c d t) :
    ∃ g : Nat → Nat → A, ∀ i j,
      (g i j = a ∨ g i (j+1) = b) ∧ (g i j = c ∨ g (i+1) j = d) :=
  ⟨fun i j => t (parity i) (parity j), fun i j => h (parity i) (parity j)⟩

private theorem horizontal {A : Type} {a b c d x0 x1 x2 x3 x4 x5 x6 x7 x8 : A}
    (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d)
    (diff : a ≠ b)
    (h0 : x0 = a ∨ x1 = b)
    (h1 : x0 = c ∨ x3 = d)
    (h2 : x1 = a ∨ x2 = b)
    (h3 : x1 = c ∨ x4 = d)
    (h4 : x2 = c ∨ x5 = d)
    (h5 : x3 = a ∨ x4 = b)
    (h6 : x3 = c ∨ x6 = d)
    (h7 : x4 = a ∨ x5 = b)
    (h8 : x4 = c ∨ x7 = d)
    (h9 : x5 = c ∨ x8 = d)
    (h10 : x6 = a ∨ x7 = b)
    (h11 : x7 = a ∨ x8 = b) : False := by
  cases h0 with
  | inl v0 =>
    cases h1 with
    | inl v1 => exact ac (v0.symm.trans v1)
    | inr v1 =>
      cases h5 with
      | inl v5 => exact ad (v5.symm.trans v1)
      | inr v5 =>
        cases h3 with
        | inl v3 =>
          cases h2 with
          | inl v2 => exact ac (v2.symm.trans v3)
          | inr v2 =>
            cases h4 with
            | inl v4 => exact bc (v2.symm.trans v4)
            | inr v4 =>
              cases h7 with
              | inl v7 => exact diff (v7.symm.trans v5)
              | inr v7 => exact bd (v7.symm.trans v4)
        | inr v3 => exact bd (v5.symm.trans v3)
  | inr v0 =>
    cases h2 with
    | inl v2 => exact diff (v2.symm.trans v0)
    | inr v2 =>
      cases h3 with
      | inl v3 => exact bc (v0.symm.trans v3)
      | inr v3 =>
        cases h4 with
        | inl v4 => exact bc (v2.symm.trans v4)
        | inr v4 =>
          cases h7 with
          | inl v7 => exact ad (v7.symm.trans v3)
          | inr v7 => exact bd (v7.symm.trans v4)

private theorem vertical {A : Type} {a b c d x0 x1 x2 x3 x4 x5 x6 x7 x8 : A}
    (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d)
    (diff : c ≠ d)
    (h0 : x0 = a ∨ x1 = b)
    (h1 : x0 = c ∨ x3 = d)
    (h2 : x1 = a ∨ x2 = b)
    (h3 : x1 = c ∨ x4 = d)
    (h4 : x2 = c ∨ x5 = d)
    (h5 : x3 = a ∨ x4 = b)
    (h6 : x3 = c ∨ x6 = d)
    (h7 : x4 = a ∨ x5 = b)
    (h8 : x4 = c ∨ x7 = d)
    (h9 : x5 = c ∨ x8 = d)
    (h10 : x6 = a ∨ x7 = b)
    (h11 : x7 = a ∨ x8 = b) : False := by
  cases h0 with
  | inl v0 =>
    cases h1 with
    | inl v1 => exact ac (v0.symm.trans v1)
    | inr v1 =>
      cases h5 with
      | inl v5 => exact ad (v5.symm.trans v1)
      | inr v5 =>
        cases h3 with
        | inl v3 =>
          cases h2 with
          | inl v2 => exact ac (v2.symm.trans v3)
          | inr v2 =>
            cases h4 with
            | inl v4 => exact bc (v2.symm.trans v4)
            | inr v4 =>
              cases h6 with
              | inl v6 => exact diff (v6.symm.trans v1)
              | inr v6 =>
                cases h7 with
                | inl v7 =>
                  cases h8 with
                  | inl v8 => exact bc (v5.symm.trans v8)
                  | inr v8 =>
                    cases h10 with
                    | inl v10 => exact ad (v10.symm.trans v6)
                    | inr v10 => exact bd (v10.symm.trans v8)
                | inr v7 => exact bd (v7.symm.trans v4)
        | inr v3 => exact bd (v5.symm.trans v3)
  | inr v0 =>
    cases h3 with
    | inl v3 => exact bc (v0.symm.trans v3)
    | inr v3 =>
      cases h5 with
      | inl v5 =>
        cases h1 with
        | inl v1 =>
          cases h6 with
          | inl v6 => exact ac (v5.symm.trans v6)
          | inr v6 =>
            cases h7 with
            | inl v7 => exact ad (v7.symm.trans v3)
            | inr v7 =>
              cases h4 with
              | inl v4 =>
                cases h2 with
                | inl v2 =>
                  cases h8 with
                  | inl v8 => exact diff (v8.symm.trans v3)
                  | inr v8 =>
                    cases h10 with
                    | inl v10 => exact ad (v10.symm.trans v6)
                    | inr v10 => exact bd (v10.symm.trans v8)
                | inr v2 => exact bc (v2.symm.trans v4)
              | inr v4 => exact bd (v7.symm.trans v4)
        | inr v1 => exact ad (v5.symm.trans v1)
      | inr v5 => exact bd (v5.symm.trans v3)

theorem classify {A : Type} {a b c d : A} (x : Nat → Nat → A)
    (h : ∀ i j, i < 3 → j < 2 → x i j = a ∨ x i (j+1) = b)
    (v : ∀ i j, i < 2 → j < 3 → x i j = c ∨ x (i+1) j = d) :
    ∃ t, Valid a b c d t := by
  let _ : DecidableEq A := Classical.typeDecidableEq A
  by_cases ac : a = c
  · exact ⟨fun _ _ => a, fun _ _ => ⟨Or.inl rfl, Or.inl ac⟩⟩
  by_cases ad : a = d
  · exact ⟨fun _ _ => a, fun _ _ => ⟨Or.inl rfl, Or.inr ad⟩⟩
  by_cases bc : b = c
  · exact ⟨fun _ _ => b, fun _ _ => ⟨Or.inr rfl, Or.inl bc⟩⟩
  by_cases bd : b = d
  · exact ⟨fun _ _ => b, fun _ _ => ⟨Or.inr rfl, Or.inr bd⟩⟩
  have ab : a = b := Classical.byContradiction fun diff => horizontal ac ad bc bd diff (h 0 0 (by decide) (by decide)) (v 0 0 (by decide) (by decide)) (h 0 1 (by decide) (by decide)) (v 0 1 (by decide) (by decide)) (v 0 2 (by decide) (by decide)) (h 1 0 (by decide) (by decide)) (v 1 0 (by decide) (by decide)) (h 1 1 (by decide) (by decide)) (v 1 1 (by decide) (by decide)) (v 1 2 (by decide) (by decide)) (h 2 0 (by decide) (by decide)) (h 2 1 (by decide) (by decide))
  have cd : c = d := Classical.byContradiction fun diff => vertical ac ad bc bd diff (h 0 0 (by decide) (by decide)) (v 0 0 (by decide) (by decide)) (h 0 1 (by decide) (by decide)) (v 0 1 (by decide) (by decide)) (v 0 2 (by decide) (by decide)) (h 1 0 (by decide) (by decide)) (v 1 0 (by decide) (by decide)) (h 1 1 (by decide) (by decide)) (v 1 1 (by decide) (by decide)) (v 1 2 (by decide) (by decide)) (h 2 0 (by decide) (by decide)) (h 2 1 (by decide) (by decide))
  subst b
  subst d
  refine ⟨fun i j => if i = j then a else c, ?_⟩
  intro i j
  cases i <;> cases j <;> simp

theorem infinite_of_three {A : Type} {a b c d : A} (x : Nat → Nat → A)
    (h : ∀ i j, i < 3 → j < 2 → x i j = a ∨ x i (j+1) = b)
    (v : ∀ i j, i < 2 → j < 3 → x i j = c ∨ x (i+1) j = d) :
    ∃ g : Nat → Nat → A, ∀ i j,
      (g i j = a ∨ g i (j+1) = b) ∧ (g i j = c ∨ g (i+1) j = d) := by
  obtain ⟨t, ht⟩ := classify x h v
  exact extend ht

#print axioms classify
#print axioms infinite_of_three
end Square4.Product

