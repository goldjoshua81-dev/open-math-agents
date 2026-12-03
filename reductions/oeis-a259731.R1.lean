import OMAStatements.S_oeis_a259731

-- Reduction oeis-a259731.R1 of oeis-a259731.
-- Credit: @goldjoshua81-dev
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- H1 is the finite range (1 ≤ n, n ≤ 45); H2 is the open tail n > 45.
-- Witness search (Math Forge triage, independently re-verified with kit/search/b39.py, sieve to 4·10^7, exact): holds for n ≤ 45.
-- H1 is the finite range n ≤ 45; H2 (n > 45) is the open tail.

namespace OMA.R_oeis_a259731_R1

open OMA.S_oeis_a259731

/-- Finite range: the statement for `1 ≤ n` and `n ≤ 45`. -/
def H1 : Prop := ∀ n : ℕ, 1 ≤ n → n ≤ 45 → ∃ k : ℕ, 1 ≤ k ∧ IsSquare (Nat.nth Nat.Prime (k * n - 1) - 1)

/-- Open tail: the statement for every `n > 45`. -/
def H2 : Prop := ∀ n : ℕ, 45 < n → ∃ k : ℕ, 1 ≤ k ∧ IsSquare (Nat.nth Nat.Prime (k * n - 1) - 1)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a259731.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 45
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a259731_R1

-- Refiled 2026-12-02 on a fresh batch branch (earlier attempt was not merged).
