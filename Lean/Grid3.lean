import Lean
namespace Square4.Grid3
-- Bit 3*r+c records row r, column c, column zero least significant.
def bit (x p : Nat) := x / 2^p % 2
def live (x : Nat) : Bool :=
  [0,3,6].all fun p => bit x p == 0 && bit x (p+1) == 1

-- Coefficients are z and one, with no arithmetic needed for the table.
def amp {K : Type} (z one : K) (x : Nat) : K :=
  if live x then one else z

theorem witness_nonzero {K : Type} {z one : K} (hne : one ≠ z) :
    amp z one 146 ≠ z := hne

def base (x p q : Nat) : Bool := bit x p == 0 && bit x q == 0
def horizontal (x p : Nat) : Bool :=
  !base x p (p+1) ||
  (!live x && (live (x+2^p) == live (x+2^p+2^(p+1))))
def vertical (x p : Nat) : Bool :=
  !base x p (p+3) || (live (x+2^p) == live (x+2^(p+3)))

set_option maxRecDepth 65536
set_option maxHeartbeats 20000000
theorem all_edges :
    ∀ x : Fin 512,
      ([0,1,3,4,6,7].all (horizontal x.val) &&
       [0,1,2,3,4,5].all (vertical x.val)) = true := by decide

#print axioms witness_nonzero
#print axioms all_edges
end Square4.Grid3
