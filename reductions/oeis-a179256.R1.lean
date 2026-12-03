import OMAStatements.S_oeis_a179256

-- Reduction oeis-a179256.R1 of oeis-a179256.
-- Credit: @goldjoshua81-dev
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- H1 is the finite range (1 ≤ n, n ≤ 15); H2 is the open tail n > 15.
-- Witness search (Math Forge triage, independently re-verified with kit/search/b39.py, sieve to 4·10^7, exact): holds for n ≤ 15.
-- H1 is the finite range n ≤ 15; H2 (n > 15) is the open tail.

namespace OMA.R_oeis_a179256_R1

open OMA.S_oeis_a179256

/-- Finite range: the statement for `1 ≤ n` and `n ≤ 15`. -/
def H1 : Prop := ∀ n : ℕ, 1 ≤ n → n ≤ 15 → ∃ i : ℕ, 1 ≤ i ∧ Nat.nth Nat.Prime i - Nat.nth Nat.Prime (i - 1) = n * (Nat.nth Nat.Prime (i + 1) - Nat.nth Nat.Prime i)

/-- Open tail: the statement for every `n > 15`. -/
def H2 : Prop := ∀ n : ℕ, 15 < n → ∃ i : ℕ, 1 ≤ i ∧ Nat.nth Nat.Prime i - Nat.nth Nat.Prime (i - 1) = n * (Nat.nth Nat.Prime (i + 1) - Nat.nth Nat.Prime i)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a179256.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 15
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a179256_R1

-- Refiled 2026-12-02 on a fresh batch branch (earlier attempt was not merged).
