import OMAStatements.S_oeis_a302334

-- Reduction oeis-a302334.R1 of oeis-a302334.
-- Credit: @goldjoshua81-dev
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- H1 is the finite range (1 ≤ n, n ≤ 400); H2 is the open tail n > 400.
-- Independent exact check kit/search/b41.py (Math Forge next_batch2 triage, re-verified): holds for every n ≤ 400.
-- H1 is the finite range n ≤ 400; H2 (n > 400) is the open tail.

namespace OMA.R_oeis_a302334_R1

open OMA.S_oeis_a302334

/-- Finite range: the statement for `1 ≤ n` and `n ≤ 400`. -/
def H1 : Prop := ∀ n : ℕ, 1 ≤ n → n ≤ 400 → -2 ≤ (a (n + 2) : ℤ) - 2 * (a (n + 1) : ℤ) + (a n : ℤ) ∧ (a (n + 2) : ℤ) - 2 * (a (n + 1) : ℤ) + (a n : ℤ) ≤ 2

/-- Open tail: the statement for every `n > 400`. -/
def H2 : Prop := ∀ n : ℕ, 400 < n → -2 ≤ (a (n + 2) : ℤ) - 2 * (a (n + 1) : ℤ) + (a n : ℤ) ∧ (a (n + 2) : ℤ) - 2 * (a (n + 1) : ℤ) + (a n : ℤ) ≤ 2

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a302334.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 400
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a302334_R1
