import OMAStatements.S_oeis_a279616

-- Reduction oeis-a279616.R1 of oeis-a279616.
-- Credit: @goldjoshua81-dev
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- H1 is the finite range (1 ≤ n, n ≤ 60); H2 is the open tail n > 60.
-- Witness search (Math Forge triage, independently re-verified with kit/search/b38.py, exact integers): holds for n ≤ 60.
-- H1 is the finite range n ≤ 60; H2 (n > 60) is the open tail.

namespace OMA.R_oeis_a279616_R1

open OMA.S_oeis_a279616

/-- Finite range: the statement for `1 ≤ n` and `n ≤ 60`. -/
def H1 : Prop := ∀ n : ℕ, 1 ≤ n → n ≤ 60 → ∃ w t : ℕ, IsTerm t ∧ n = w ^ 2 + t

/-- Open tail: the statement for every `n > 60`. -/
def H2 : Prop := ∀ n : ℕ, 60 < n → ∃ w t : ℕ, IsTerm t ∧ n = w ^ 2 + t

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a279616.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 60
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a279616_R1
