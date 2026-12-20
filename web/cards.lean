import Mathlib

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


-- switch seats
def swap : Card → Card
  | .mk l r => .mk (r.map swap) (l.map swap)

-- is x ≤ y? play the difference; Right, first, loses
def leq (x y : Card) : Bool :=
  !wins 20 false [y, swap x]


def quarter : Card := .mk [zero] [half]
def threeQ : Card := .mk [half] [one]
def two : Card := .mk [one] []

def numbers : List Card :=
  [zero, quarter, half, threeQ, one, two]

-- can every two be compared?
def lined (s : List Card) : Bool :=
  s.all fun x => s.all fun y => leq x y || leq y x

/- How to use: put cards in the [ ] below; who wins?
   To see it, press "All Messages" (right/below).
   zero one two half quarter threeQ star, swap half -/
#eval judge [half, half, swap one]
