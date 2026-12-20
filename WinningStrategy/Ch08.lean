import Mathlib

namespace Ch08

-- 1/(n+1) goes to 0
theorem conv : ∀ ε : ℝ, 0 < ε →
    ∃ N : ℕ, ∀ n ≥ N, 1 / ((n : ℝ) + 1) < ε := by
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  use N
  intro n hn
  have h : (N : ℝ) ≤ n := by exact_mod_cast hn
  calc 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by
        gcongr
    _ < ε := hN

-- swap the order, and it is a different game
example : ∀ x : ℤ, ∃ y : ℤ, x < y :=
  fun x => ⟨x + 1, by omega⟩

example : ¬ ∃ y : ℤ, ∀ x : ℤ, x < y := by
  rintro ⟨y, h⟩
  have := h y
  omega

-- an n-move game; h is the list of values so far
mutual
def Me {M : Type} (W : List M → Prop) :
    ℕ → List M → Prop
  | 0, h => W h
  | n + 1, h => ∃ x, You W n (h ++ [x])
def You {M : Type} (W : List M → Prop) :
    ℕ → List M → Prop
  | 0, h => W h
  | n + 1, h => ∀ y, Me W n (h ++ [y])
end

example (W : List ℕ → Prop) :
    Me W 3 [] ↔ ∃ x, ∀ y, ∃ z, W [x, y, z] := by
  rfl

theorem swap {M : Type} (W : List M → Prop)
    (n : ℕ) : ∀ h,
    (¬ Me W n h ↔ You (fun l => ¬ W l) n h) ∧
    (¬ You W n h ↔ Me (fun l => ¬ W l) n h) := by
  induction n with
  | zero => intro h; exact ⟨.rfl, .rfl⟩
  | succ n ih =>
    intro h
    constructor
    · rw [Me, You, not_exists]
      exact forall_congr' fun x => (ih _).2
    · rw [You, Me, not_forall]
      exact exists_congr fun y => (ih _).1

theorem someone_wins {M : Type}
    (W : List M → Prop) (n : ℕ) :
    Me W n [] ∨ You (fun l => ¬ W l) n [] := by
  by_cases h : Me W n []
  · exact .inl h
  · exact .inr ((swap W n []).1.1 h)

-- 8.5 A winning strategy is a function
theorem strategy {A B : Type} (R : A → B → Prop) :
    (∀ a, ∃ b, R a b) ↔
    ∃ f : A → B, ∀ a, R a (f a) := by
  constructor
  · intro h
    choose f hf using h
    exact ⟨f, hf⟩
  · rintro ⟨f, hf⟩ a
    exact ⟨f a, hf a⟩

#print axioms strategy

-- a winning strategy we can compute
def answer (ε : ℚ) : ℕ := ⌈1 / ε⌉₊

#eval answer (1 / 10)
#eval answer (3 / 1000)

theorem answer_wins (ε : ℚ) (hε : 0 < ε) (n : ℕ)
    (hn : answer ε ≤ n) : 1 / ((n : ℚ) + 1) < ε := by
  have h : 1 / ε ≤ n := by
    have h1 := Nat.le_ceil (1 / ε)
    have h2 : (answer ε : ℚ) ≤ n := by
      exact_mod_cast hn
    exact h1.trans h2
  rw [div_lt_comm₀ (by positivity) hε]
  linarith

-- Write it yourself: answer
theorem smaller : ∀ x : ℤ, ∃ y : ℤ, y < x := by
  intro x
  use x - 1
  omega

end Ch08
