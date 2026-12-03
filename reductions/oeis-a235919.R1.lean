import OMAStatements.S_oeis_a235919

-- Reduction oeis-a235919.R1 of oeis-a235919.
-- Credit: @goldjoshua81-dev
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- H1 is the finite range (24 < n, n ≤ 500); H2 is the open tail n > 500.
-- Witness search (Math Forge triage, independently re-verified with kit/search/b38.py, exact integers): holds for 25 ≤ n ≤ 500.
-- H1 is the finite range n ≤ 500; H2 (n > 500) is the open tail.

namespace OMA.R_oeis_a235919_R1

open OMA.S_oeis_a235919

/-- Finite range: the statement for `24 < n` and `n ≤ 500`. -/
def H1 : Prop := ∀ n : ℕ, 24 < n → n ≤ 500 → ∃ k p : ℕ, 0 < k ∧ k < n - 2 ∧ p = Nat.nth Nat.Prime (k - 1) + Nat.totient (n - k) / 2 ∧ p.Prime ∧ (Nat.nth Nat.Prime (p - 1) - p + 1).Prime ∧ ((p ^ 2 - 1) / 4 - Nat.nth Nat.Prime (p - 1)).Prime

/-- Open tail: the statement for every `n > 500`. -/
def H2 : Prop := ∀ n : ℕ, 500 < n → ∃ k p : ℕ, 0 < k ∧ k < n - 2 ∧ p = Nat.nth Nat.Prime (k - 1) + Nat.totient (n - k) / 2 ∧ p.Prime ∧ (Nat.nth Nat.Prime (p - 1) - p + 1).Prime ∧ ((p ^ 2 - 1) / 4 - Nat.nth Nat.Prime (p - 1)).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a235919.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 500
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a235919_R1

-- Refiled 2026-12-02 on a fresh batch branch (earlier attempt was not merged).
