import OMAStatements.S_oeis_a259764

-- Reduction oeis-a259764.R1 of oeis-a259764.
-- Credit: @goldjoshua81-dev
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- H1 is the finite range (1 ≤ n, n ≤ 16); H2 is the open tail n > 16.
-- Witness search (Math Forge triage, independently re-verified with kit/search/b39.py, sieve to 4·10^7, exact): holds for n ≤ 16.
-- H1 is the finite range n ≤ 16; H2 (n > 16) is the open tail.

namespace OMA.R_oeis_a259764_R1

open OMA.S_oeis_a259764

/-- Finite range: the statement for `1 ≤ n` and `n ≤ 16`. -/
def H1 : Prop := ∀ n : ℕ, 1 ≤ n → n ≤ 16 → ∃ p : ℕ, p.Prime ∧ IsSquare (Nat.nth Nat.Prime (p * n - 1) - 1)

/-- Open tail: the statement for every `n > 16`. -/
def H2 : Prop := ∀ n : ℕ, 16 < n → ∃ p : ℕ, p.Prime ∧ IsSquare (Nat.nth Nat.Prime (p * n - 1) - 1)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a259764.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 16
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a259764_R1
