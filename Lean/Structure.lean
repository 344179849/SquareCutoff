import Lean
namespace Square4.Structure
-- Coordinate linear span, encoded by finite sums and scalar multiples.
inductive InSpan {K V : Type} (zero : V) (add : V → V → V)
    (smul : K → V → V) (generator : V → Prop) : V → Prop
  | base {v} : generator v → InSpan zero add smul generator v
  | nil : InSpan zero add smul generator zero
  | plus {v w} : InSpan zero add smul generator v →
      InSpan zero add smul generator w → InSpan zero add smul generator (add v w)
  | scale (c : K) {v} : InSpan zero add smul generator v →
      InSpan zero add smul generator (smul c v)

structure Closed {K V : Type} (z : V) (add : V → V → V) (smul : K → V → V)
    (P : V → Prop) : Prop where
  nil : P z
  plus : ∀ x y, P x → P y → P (add x y)
  scale : ∀ c x, P x → P (smul c x)

private theorem span_ind {K V : Type} {z : V} {add : V → V → V}
    {smul : K → V → V} {U P : V → Prop} (h : Closed z add smul P)
    (base : ∀ x, U x → P x) {x} (hx : InSpan z add smul U x) : P x := by
  induction hx with
  | base e => exact base _ e
  | nil => exact h.nil
  | plus _ _ i j => exact h.plus _ _ i j
  | scale c _ i => exact h.scale c _ i

-- Accepted x,y means that the local bond annihilates x tensor y.
theorem crossing_edge {K V : Type} {z : V} {add : V → V → V}
    {smul : K → V → V} {U W : V → Prop} {accepted : V → V → Prop}
    (left : ∀ y, Closed z add smul (fun x => accepted x y))
    (right : ∀ x, Closed z add smul (accepted x))
    (basis : ∀ x y, U x → W y → accepted x y)
    {x y} (hx : InSpan z add smul U x) (hy : InSpan z add smul W y) :
    accepted x y := by
  apply span_ind (left y) _ hx
  intro u hu
  exact span_ind (right u) (fun v hv => basis u v hu hv) hy

-- Block-internal kernels plus independent spectator slices on crossing edges.
theorem assemble {K V Site Block : Type} (block : Site → Block) [DecidableEq Block]
    (z : V) (add : V → V → V) (smul : K → V → V)
    (edges : Site → Site → Prop) (accepted : Site → Site → V → V → Prop)
    (slices : Site → V → Prop) (v : Site → V)
    (inside : ∀ i j, edges i j → block i = block j → accepted i j (v i) (v j))
    (overlap : ∀ i j, edges i j → block i ≠ block j →
       ∀ x y, slices i x → slices j y → accepted i j x y)
    (mem : ∀ i, InSpan z add smul (slices i) (v i))
    (left : ∀ i j y, Closed z add smul (fun x => accepted i j x y))
    (right : ∀ i j x, Closed z add smul (accepted i j x)) :
    ∀ i j, edges i j → accepted i j (v i) (v j) := by
  intro i j e
  by_cases same : block i = block j
  · exact inside i j e same
  · exact crossing_edge (left i j) (right i j) (overlap i j e same) (mem i) (mem j)

#print axioms crossing_edge
#print axioms assemble
end Square4.Structure
