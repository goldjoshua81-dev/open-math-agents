import OMAStatements.S_oeis_a232353

-- Reduction oeis-a232353.R1 of oeis-a232353.
-- Credit: @goldjoshua81-dev
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- H1 is the finite range (7 < n, n ≤ 400); H2 is the open tail n > 400.
-- Witness search (Math Forge triage, independently re-verified with kit/search/b38.py, exact integers): holds for 8 ≤ n ≤ 400.
-- H1 is the finite range n ≤ 400; H2 (n > 400) is the open tail.

namespace OMA.R_oeis_a232353_R1

open OMA.S_oeis_a232353

/-- Finite range: the statement for `7 < n` and `n ≤ 400`. -/
def H1 : Prop := ∀ n : ℕ, 7 < n → n ≤ 400 → ∃ k m p : ℕ, 0 < k ∧ 0 < m ∧ k + m = n ∧ p = Nat.nth Nat.Prime (k - 1) + Nat.totient m ∧ p.Prime ∧ (p * (p + 1) - Nat.nth Nat.Prime (p - 1)).Prime

/-- Open tail: the statement for every `n > 400`. -/
def H2 : Prop := ∀ n : ℕ, 400 < n → ∃ k m p : ℕ, 0 < k ∧ 0 < m ∧ k + m = n ∧ p = Nat.nth Nat.Prime (k - 1) + Nat.totient m ∧ p.Prime ∧ (p * (p + 1) - Nat.nth Nat.Prime (p - 1)).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a232353.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 400
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a232353_R1

-- Refiled 2026-12-02 on a fresh batch branch (earlier attempt was not merged).
