import Mathlib

namespace Ch00

example : ∀ x : ℤ, ∃ y : ℤ, x < y := by
  intro x
  use x + 1
  omega

example (h : ∃ n : ℕ, 10 < n) : ∃ m : ℕ, 9 < m := by
  obtain ⟨n, hn⟩ := h
  use n
  omega

end Ch00

namespace Ch00b

def win : ℕ → Bool
  | 0 => false
  | 1 => !win 0
  | 2 => !win 1 || !win 0
  | n + 3 => !win (n + 2) || !win (n + 1) || !win n

#eval (List.range 13).map win

-- if leaving n loses, leaving 1 to 3 more wins
theorem give (n : ℕ) (h : win n = false) :
    win (n + 1) = true ∧ win (n + 2) = true ∧
      win (n + 3) = true := by
  rcases n with _ | _ | _ | n <;> simp_all [win]

theorem four (k : ℕ) : win (4 * k) = false := by
  induction k with
  | zero => rfl
  | succ k ih =>
    obtain ⟨h1, h2, h3⟩ := give (4 * k) ih
    change (!win (4 * k + 3) || !win (4 * k + 2) ||
      !win (4 * k + 1)) = false
    rw [h1, h2, h3]
    rfl

end Ch00b
