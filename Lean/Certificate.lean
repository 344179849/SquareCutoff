import Lean
namespace Square4.Certificate
-- The 24 rows come in 12 pairs. Inserting 00, 10, 11 into the
-- two spectator bits gives the three column indices of each pair.
def base (t : Nat) : Nat :=
  let s := t % 4
  match t / 4 with
  | 0 => s
  | 1 => (s / 2) * 8 + s % 2
  | _ => s * 4

def step (t : Nat) : Nat := 4 / 2^(t / 4)
def coeff (r j : Nat) : Int :=
  let t := r / 2
  let n := base t
  if r % 2 = 0 then (if j = n then 1 else 0)
  else if j = n + 2 * step t then 1
  else if j = n + 3 * step t then -1 else 0

-- Encode each left inverse row as a list of signed input row numbers.
def paths : List (List (Nat × Int)) := [
  [(0, 1)],
  [(2, 1)],
  [(4, 1)],
  [(6, 1)],
  [(18, 1)],
  [(11, 1), (19, -1), (9, -1), (18, 1)],
  [(9, -1), (18, 1)],
  [(19, -1), (9, -1), (18, 1)],
  [(12, 1)],
  [(14, 1)],
  [(5, 1), (13, -1), (22, 1)],
  [(7, 1), (15, -1), (3, -1), (14, 1)],
  [(22, 1)],
  [(3, -1), (14, 1)],
  [(13, -1), (22, 1)],
  [(15, -1), (3, -1), (14, 1)]]

def entry (i j : Nat) : Int :=
  ((paths.get! i).map (fun t => t.2 * coeff t.1 j)).foldl (· + ·) 0

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000
theorem integer_left_inverse :
    ∀ i j : Fin 16, entry i.val j.val = (if i = j then 1 else 0) := by decide
#print axioms integer_left_inverse
end Square4.Certificate
