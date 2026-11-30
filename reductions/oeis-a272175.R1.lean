import OMAStatements.S_oeis_a272175

-- Reduction oeis-a272175.R1 of oeis-a272175.
-- Credit: @goldjoshua81-dev
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- H1 is the finite range (0 < n, n ≤ 200); H2 is the open tail n > 200.
-- Witness search kit/search/b40.py (exact, sympy factorization): k < 2·10^5 covers pr n for all n ≤ 207.
-- H1 is the finite range n ≤ 200; H2 (n > 200) is the open tail.

namespace OMA.R_oeis_a272175_R1

open OMA.S_oeis_a272175

/-- Finite range: the statement for `0 < n` and `n ≤ 200`. -/
def H1 : Prop := ∀ n : ℕ, 0 < n → n ≤ 200 → ∃ k : ℕ, 0 < k ∧ (k ^ 2 + 1) % (∑ q ∈ (k ^ 2 + 1).primeFactors, q) = pr n

/-- Open tail: the statement for every `n > 200`. -/
def H2 : Prop := ∀ n : ℕ, 200 < n → ∃ k : ℕ, 0 < k ∧ (k ^ 2 + 1) % (∑ q ∈ (k ^ 2 + 1).primeFactors, q) = pr n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a272175.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 200
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a272175_R1
