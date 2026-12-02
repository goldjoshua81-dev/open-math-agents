import OMAStatements.S_oeis_a006560

-- Reduction oeis-a006560.R1 of oeis-a006560.
-- Credit: @goldjoshua81-dev
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- H1 is the finite range (1 ≤ n, n ≤ 4); H2 is the open tail n > 4.
-- Witness search (Math Forge triage, independently re-verified with kit/search/b39.py, sieve to 4·10^7, exact): holds for n ≤ 4.
-- H1 is the finite range n ≤ 4; H2 (n > 4) is the open tail.

namespace OMA.R_oeis_a006560_R1

open OMA.S_oeis_a006560

/-- Finite range: the statement for `1 ≤ n` and `n ≤ 4`. -/
def H1 : Prop := ∀ n : ℕ, 1 ≤ n → n ≤ 4 → ∃ i d : ℕ, 0 < d ∧ ∀ k < n, Nat.nth Nat.Prime (i + k) = Nat.nth Nat.Prime i + k * d

/-- Open tail: the statement for every `n > 4`. -/
def H2 : Prop := ∀ n : ℕ, 4 < n → ∃ i d : ℕ, 0 < d ∧ ∀ k < n, Nat.nth Nat.Prime (i + k) = Nat.nth Nat.Prime i + k * d

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a006560.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 4
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a006560_R1

-- Refiled 2026-12-02 on a fresh batch branch (earlier attempt was not merged).
