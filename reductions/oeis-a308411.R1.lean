import OMAStatements.S_oeis_a308411

-- Reduction oeis-a308411.R1 of oeis-a308411.
-- Credit: @goldjoshua81-dev
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- H1 is the finite range (1 < n, n ≤ 300); H2 is the open tail n > 300.
-- Witness search (Math Forge triage, independently re-verified with kit/search/b38.py, exact integers): holds for 2 ≤ n ≤ 3000 (k ≤ 3000).
-- H1 is the finite range n ≤ 300; H2 (n > 300) is the open tail.

namespace OMA.R_oeis_a308411_R1

open OMA.S_oeis_a308411

/-- Finite range: the statement for `1 < n` and `n ≤ 300`. -/
def H1 : Prop := ∀ n : ℕ, 1 < n → n ≤ 300 → ∃ i j k : ℕ, 0 < k ∧ (n : ℤ) = 2 ^ i * 3 ^ j + s k

/-- Open tail: the statement for every `n > 300`. -/
def H2 : Prop := ∀ n : ℕ, 300 < n → ∃ i j k : ℕ, 0 < k ∧ (n : ℤ) = 2 ^ i * 3 ^ j + s k

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a308411.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 300
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a308411_R1
