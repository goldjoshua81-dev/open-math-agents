import OMAStatements.S_oeis_a263171

-- Reduction oeis-a263171.R1 of oeis-a263171.
-- Credit: @goldjoshua81-dev
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- H1 is the finite range (1 ≤ n, n ≤ 35); H2 is the open tail n > 35.
-- Witness search (Math Forge triage, independently re-verified with kit/search/b39.py, sieve to 4·10^7, exact): holds for n ≤ 35.
-- H1 is the finite range n ≤ 35; H2 (n > 35) is the open tail.

namespace OMA.R_oeis_a263171_R1

open OMA.S_oeis_a263171

/-- Finite range: the statement for `1 ≤ n` and `n ≤ 35`. -/
def H1 : Prop := ∀ n : ℕ, 1 ≤ n → n ≤ 35 → ∃ i : ℕ, 1 ≤ i ∧ Nat.nth Nat.Prime (i + 2) - Nat.nth Nat.Prime (i + 1) = 2 * n ∧ Nat.nth Nat.Prime (i + 1) - Nat.nth Nat.Prime i = Nat.nth Nat.Prime (i + 3) - Nat.nth Nat.Prime (i + 2)

/-- Open tail: the statement for every `n > 35`. -/
def H2 : Prop := ∀ n : ℕ, 35 < n → ∃ i : ℕ, 1 ≤ i ∧ Nat.nth Nat.Prime (i + 2) - Nat.nth Nat.Prime (i + 1) = 2 * n ∧ Nat.nth Nat.Prime (i + 1) - Nat.nth Nat.Prime i = Nat.nth Nat.Prime (i + 3) - Nat.nth Nat.Prime (i + 2)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a263171.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 35
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a263171_R1
