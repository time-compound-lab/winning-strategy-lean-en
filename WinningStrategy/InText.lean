import Mathlib

-- short code from the book (longer: Code Companion)

namespace InText1

-- two holes, three pigeons: find two in one hole
example (f : ℕ → ℕ) (h : ∀ i < 3, f i < 2) :
    ∃ i j, i < j ∧ j < 3 ∧ f i = f j := by
  have h0 := h 0 (by omega)
  have h1 := h 1 (by omega)
  have h2 := h 2 (by omega)
  by_cases e : f 0 = f 1
  · use 0, 1
    omega
  · by_cases e2 : f 1 = f 2
    · use 1, 2
      omega
    · use 0, 2
      omega

end InText1

namespace InText3

-- a step to a neighbor swaps black and white
example (i j : ℕ) (h : (i + j) % 2 = 0) :
    (i + (j + 1)) % 2 = 1 := by
  omega

-- if black and white pair up one to one, same count
example (black white pairs : ℕ)
    (h1 : black = pairs) (h2 : white = pairs)
    (h3 : black = 30) (h4 : white = 32) :
    False := by
  omega

-- Write it yourself: answer
example : ∃ i j : ℕ, (i = 0 ∨ i = 7) ∧
    (j = 0 ∨ j = 7) ∧ (i + j) % 2 = 1 := by
  use 0, 7
  decide

end InText3

namespace InText4

-- multiply two that flip together: no change
example (s c : ℤ) : (-1 * s) * (-1 * c) = s * c := by
  ring

-- unchanged by one move means unchanged by any
theorem never_changes (value : ℕ → ℤ)
    (h : ∀ k, value (k + 1) = value k) (n : ℕ) :
    value n = value 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [h n, ih]

-- Write it yourself: answer
example (value : ℕ → ℤ)
    (h : ∀ k, value (k + 1) = value k)
    (h0 : value 0 = -1) : value 100 ≠ 1 := by
  rw [never_changes value h 100]
  omega

end InText4

namespace InText5

-- one more step, and the total stays even
example (a b c : ℕ) (h : (a + b) % 2 = 0) :
    (a + (b + c) + c) % 2 = 0 := by
  omega

-- four land masses don't fit in a start and an end
example : ¬ ∃ u v : Fin 4, ∀ x, x = u ∨ x = v := by
  decide

-- Write it yourself: answer
example : ∃ u v : Fin 2, ∀ x, x = u ∨ x = v := by
  use 0, 1
  decide

end InText5

namespace InText6

-- the number of moves to move n disks
def steps : ℕ → ℕ
  | 0 => 0
  | n + 1 => steps n + 1 + steps n

#eval (List.range 8).map steps

theorem steps_eq (n : ℕ) : steps n + 1 = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [steps, pow_succ]
    omega

-- Write it yourself: answer
example : ∃ n, 1000 < steps n := by
  use 10
  have h := steps_eq 10
  omega

end InText6

namespace InText7

-- positions the player to move can always win
inductive Win {P : Type*} (move : P → P → Prop) :
    P → Prop
  | mk {p q : P} : move p q →
      (∀ r, move q r → Win move r) → Win move p

-- take-away: take 1 to 3 stones
def Take (n m : ℕ) : Prop := m < n ∧ n ≤ m + 3

-- 3 stones: the player to move wins
theorem win_three : Win Take 3 := by
  apply Win.mk (q := 0)
  · unfold Take
    omega
  · intro r h
    unfold Take at h
    omega

-- Write it yourself: answer
theorem win_two : Win Take 2 := by
  apply Win.mk (q := 0)
  · unfold Take
    omega
  · intro r h
    unfold Take at h
    omega

end InText7

namespace InText8

example : ¬ ∃ y : ℤ, ∀ x : ℤ, x < y := by
  intro h
  obtain ⟨y, hy⟩ := h
  have := hy y
  omega

end InText8

namespace InText9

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

#eval reply [1, 5, 7]

-- Write it yourself: answer
example :
    ∃ k, k < 7 ∧ nimSum [3, 5, k] = 0 := by
  use 6
  decide

#eval reply [1, 3, 4]
#eval reply [1, 2, 2]
#eval reply [1, 0, 2]
#eval reply [1, 0, 0]
#eval reply [3, 5, 6]

end InText9

namespace InText10

-- either some move wins, or no move wins
example (good : ℕ → Prop) :
    (∃ c, good c) ∨ (∀ c, ¬ good c) := by
  by_cases h : ∃ c, good c
  · left
    exact h
  · right
    intro c hc
    exact h ⟨c, hc⟩

-- Write it yourself: answer
example (good : ℕ → Prop) (h : good 3) :
    ∃ c, good c := by
  use 3

end InText10

namespace InText11

-- "Changes": move only left, and the total changes
example (a a' b : ℕ) (h : a' ^^^ b = a ^^^ b) :
    a' = a := by
  have h2 : a' ^^^ b ^^^ b = a ^^^ b ^^^ b := by
    rw [h]
  simpa [Nat.xor_assoc] using h2

-- the value after Marcus's six moves
#eval [1 ^^^ 3, 0 ^^^ 3, 3 ^^^ 3,
  2 ^^^ 2, 2 ^^^ 1, 2 ^^^ 0]

-- Write it yourself: answer
example : ∃ k, k < 5 ∧ (7 % 4) ^^^ k = 0 := by
  use 3
  decide

end InText11

namespace InText12

-- card: Left's options and Right's options
inductive Card
  | mk (left right : List Card)

-- one card's options (true: Left, false: Right)
def goes : Bool → Card → List Card
  | true, .mk l _ => l
  | false, .mk _ r => r

-- one card's longest play (counting up to n moves)
def hands : ℕ → Card → ℕ
  | 0, _ => 0
  | n + 1, .mk l r => (l ++ r).foldl
      (fun m x => max m (hands n x + 1)) 0

-- cards side by side: every board after one move
def after (me : Bool) : List Card → List (List Card)
  | [] => []
  | x :: s => (goes me x).map (· :: s) ++
      (after me s).map (x :: ·)

-- can me, to play next, win (ends within k moves)?
def wins : ℕ → Bool → List Card → Bool
  | 0, _, _ => false
  | k + 1, me, s =>
    (after me s).any fun t => !wins k (!me) t

def judge (s : List Card) : String :=
  if 20 < (s.map (hands 21)).sum then
    "Over 20 moves, so I can't answer"
  else match wins 20 true s, wins 20 false s with
  | true, true => "First player wins"
  | true, false => "Left always wins"
  | false, true => "Right always wins"
  | false, false => "Second player wins"

def zero : Card := .mk [] []
def one : Card := .mk [zero] []
def minusOne : Card := .mk [] [zero]
def star : Card := .mk [zero] [zero]
def half : Card := .mk [zero] [one]

#eval judge [half, half, minusOne]

-- Write it yourself: answer
#eval judge [half, half, half, minusOne]
#eval judge [half, star]
#eval judge [star, star]
#eval judge [half]
#eval judge [star]

-- refuse correctly past 20 moves (review 2026-12-21)
#eval judge [(List.range 10).foldl (fun g _ => Card.mk [g] []) zero,
  (List.range 9).foldl (fun g _ => Card.mk [g] []) zero, minusOne]
#eval judge [(List.range 11).foldl (fun g _ => Card.mk [g] []) zero,
  (List.range 9).foldl (fun g _ => Card.mk [g] []) zero, minusOne]
#eval judge [(List.range 30).foldl (fun g _ => Card.mk [g] []) zero]

-- switch seats
def swap : Card → Card
  | .mk l r => .mk (r.map swap) (l.map swap)

-- is x ≤ y? play the difference; Right, first, loses
def leq (x y : Card) : Bool :=
  !wins 20 false [y, swap x]

#eval leq half one
#eval leq one half

#eval leq star zero
#eval leq zero star
#eval leq half half

def quarter : Card := .mk [zero] [half]
def threeQ : Card := .mk [half] [one]
def two : Card := .mk [one] []

def numbers : List Card :=
  [zero, quarter, half, threeQ, one, two]

-- can every two be compared?
def lined (s : List Card) : Bool :=
  s.all fun x => s.all fun y => leq x y || leq y x

#eval lined numbers
#eval lined (star :: numbers)

-- the professor's three cards
#eval judge [threeQ, half, swap one]

-- for each Left move: can Left win?
#eval (after true [threeQ, half, swap one]).map
  fun t => !wins 20 false t

end InText12
