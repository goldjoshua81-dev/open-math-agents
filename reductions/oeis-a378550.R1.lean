import OMAStatements.S_oeis_a378550

-- Reduction oeis-a378550.R1 of oeis-a378550.
-- Credit: @goldjoshua81-dev
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- H1 is the finite range (1 ≤ n, n ≤ 10000); H2 is the open tail n > 10000.
-- Independent exact check kit/search/b41.py (Math Forge next_batch2 triage, re-verified): holds for every n ≤ 10000.
-- H1 is the finite range n ≤ 10000; H2 (n > 10000) is the open tail.

namespace OMA.R_oeis_a378550_R1

open OMA.S_oeis_a378550
open ArithmeticFunction

/-- Finite range: the statement for `1 ≤ n` and `n ≤ 10000`. -/
def H1 : Prop := ∀ n : ℕ, 1 ≤ n → n ≤ 10000 → a n = pow2Ind n + nondefInd n

/-- Open tail: the statement for every `n > 10000`. -/
def H2 : Prop := ∀ n : ℕ, 10000 < n → a n = pow2Ind n + nondefInd n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a378550.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 10000
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a378550_R1
