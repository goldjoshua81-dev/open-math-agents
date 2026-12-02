import OMAStatements.S_oeis_a164338

-- Reduction oeis-a164338.R1 of oeis-a164338.
-- Credit: @goldjoshua81-dev
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- H1 is the finite range (0 < n, n ≤ 5000); H2 is the open tail n > 5000.
-- Independent exact check kit/search/b41.py (Math Forge next_batch2 triage, re-verified): holds for every n ≤ 5000.
-- H1 is the finite range n ≤ 5000; H2 (n > 5000) is the open tail.

namespace OMA.R_oeis_a164338_R1

open OMA.S_oeis_a164338

/-- Finite range: the statement for `0 < n` and `n ≤ 5000`. -/
def H1 : Prop := ∀ n : ℕ, 0 < n → n ≤ 5000 → (∃ k p : ℕ, 0 < p ∧ (rats^[k + p]) n = (rats^[k]) n) ∨ (∃ k j : ℕ, (rats^[k]) n = (rats^[j]) 12334444)

/-- Open tail: the statement for every `n > 5000`. -/
def H2 : Prop := ∀ n : ℕ, 5000 < n → (∃ k p : ℕ, 0 < p ∧ (rats^[k + p]) n = (rats^[k]) n) ∨ (∃ k j : ℕ, (rats^[k]) n = (rats^[j]) 12334444)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a164338.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 5000
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a164338_R1
