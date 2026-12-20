import Mathlib

-- the XOR of all the heaps
def nimSum : List ℕ → ℕ
  | [] => 0
  | a :: s => a ^^^ nimSum s

-- find the move that makes the total 0
def best : ℕ → List ℕ → Option (List ℕ)
  | _, [] => none
  | x, a :: s =>
    if a ^^^ x < a then some ((a ^^^ x) :: s)
    else (best x s).map (a :: ·)

-- when you can't win, take 1 from the first heap
def nudge : List ℕ → List ℕ
  | [] => []
  | 0 :: s => 0 :: nudge s
  | (a + 1) :: s => a :: s

def reply (s : List ℕ) : List ℕ :=
  (best (nimSum s) s).getD (nudge s)

/- How to play: heaps of 3, 5, 7. You move first.
   Write the heaps after your move in the [ ] below.
   To see it, press "All Messages" (right/below).
   Whoever takes the last stone wins. -/
#eval reply [1, 5, 7]
