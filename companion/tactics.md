# Tactics and Names in the Code Companion

These are the ones not in the table in Appendix A of the book.

| Tactic | What it does |
| --- | --- |
| `change` | Writes the goal in a different form that is equal by definition |
| `<;>` | Applies to every goal that was split off |
| `push Not` | Pushes a negation inward |
| `let` | Gives a name to an expression |
| `simp only` | Uses only the rewrites you choose |
| `split_ifs` | Splits the cases of an `if` |
| `refine` | Gives an answer with holes (`?_`) |
| `nlinarith` | Inequalities that involve multiplication |
| `choose` | Turns “for every …, there is” into a function |
| `revert` | Moves a hypothesis back into the goal |
| `simp` | Rewrites over and over |
| `constructor` | Splits an “and” into two |
| `norm_num` | Number calculations |
| `infer_instance` | Looks up properties already registered |
| `by_contra!` | Proof by contradiction (tidying up the negation) |
| `rwa` | Rewrites, then finishes with a hypothesis |
| `generalize` | Replaces an expression with a letter |
| `subst` | Eliminates a letter using an equation |
| `injection` | If two things are built the same way, their contents are the same |
| `cases` | Splits into cases, one for each way of building |
| `rintro` | Takes things in and unpacks them |
| `calc` | A chain of equations and inequalities |
| `gcongr` | Compares the parts that have the same shape |
| `exact_mod_cast` | `exact`, after lining up type conversions |
| `positivity` | Shows that an expression is positive |
| `linarith` | Linear inequalities |
| `ext` | Compares sets element by element |
| `dsimp` | Computes by definition and tidies up |
| `classical` | Allows case splits on anything |
| `by_contra` | Proof by contradiction |

## Ways of Writing Code

| Notation | Meaning |
| --- | --- |
| `this` | A fact shown with `have` without giving it a name |
| `absurd h1 h2` | From `h1 : P` and `h2 : ¬P`, proves anything |
| `simp_all` | Rewrites both the hypotheses and the goal as far as it can |
| `ac_rfl` | Shows that expressions that differ only in order and parenthesization are equal |

## Names We Gave in Lean

| Name | Meaning | Chapter |
| --- | --- | --- |
| `Lose` | The opponent can always win | 7 |
| `WellFounded` | Moves can't go on forever | 10 |
| `Follow` | If you play $`\sigma`$'s moves, you don't lose | 10 |
| `Side` | Play two games side by side | 11 |
| `IsGrundy` | The two properties of a Grundy value | 11 |
| `mex` | The smallest natural number that doesn't appear | 11 |
| `lf zero x` | Left wins if Left moves first | 12 |
| `x.goL i` | Where a Left move leads | 12 |
| `x.goR j` | Where a Right move leads | 12 |
| `eqv` | Both $`\leq`$ hold. We regard the games as the same | 12 |
| `lf x y` | Not $`y \leq x`$ | 12 |
