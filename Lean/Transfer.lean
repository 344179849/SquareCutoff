import Lean
namespace Square4.Transfer

def parity : Nat → Bool
  | 0 => false
  | n+1 => !(parity n)

theorem two_vertex_cycle (R : Bool → Bool → Prop) {u v w : Bool}
    (uv : R u v) (vw : R v w) :
    ∃ t : Bool → Bool, ∀ i, R (t i) (t (!i)) := by
  cases u <;> cases v <;> cases w
  · exact ⟨fun _ => false, fun _ => uv⟩
  · exact ⟨fun _ => false, fun _ => uv⟩
  · refine ⟨fun i => i, ?_⟩
    intro i
    cases i <;> first | exact uv | exact vw
  · exact ⟨fun _ => true, fun _ => vw⟩
  · exact ⟨fun _ => false, fun _ => vw⟩
  · refine ⟨fun i => !i, ?_⟩
    intro i
    cases i <;> first | exact uv | exact vw
  · exact ⟨fun _ => true, fun _ => uv⟩
  · exact ⟨fun _ => true, fun _ => uv⟩

theorem infinite_walk (R : Bool → Bool → Prop) {u v w : Bool}
    (uv : R u v) (vw : R v w) :
    ∃ f : Nat → Bool, ∀ i, R (f i) (f (i+1)) := by
  obtain ⟨t, ht⟩ := two_vertex_cycle R uv vw
  exact ⟨fun i => t (parity i), fun i => ht (parity i)⟩

-- Three consecutive edge identifiers in a partial bijection with at most two edges.
theorem partial_bijection {A : Type} (src dst : Bool → A)
    (hs : ∀ i j, src i = src j → i = j)
    (hd : ∀ i j, dst i = dst j → i = j)
    (p q r : Bool) (e : dst p = src q) (f : dst q = src r) :
    p = r ∧ dst q = src p := by
  have same : p = r := by
    cases p <;> cases q <;> cases r <;> first
      | rfl
      | exact hs _ _ (e.symm.trans f)
      | exact hd _ _ (e.trans f.symm)
  exact ⟨same, same ▸ f⟩

#print axioms two_vertex_cycle
#print axioms infinite_walk
#print axioms partial_bijection
end Square4.Transfer

