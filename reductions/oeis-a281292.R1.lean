import OMAStatements.S_oeis_a281292

-- Reduction oeis-a281292.R1 of oeis-a281292.
-- Credit: @goldjoshua81-dev
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- H1 is the finite range (0 < n, n ≤ 200); H2 is the open tail n > 200.
-- Witness search (Math Forge triage, independently re-verified with kit/search/b38.py, exact integers): holds for n ≤ 200.
-- H1 is the finite range n ≤ 200; H2 (n > 200) is the open tail.

namespace OMA.R_oeis_a281292_R1

open OMA.S_oeis_a281292

/-- Finite range: the statement for `0 < n` and `n ≤ 200`. -/
def H1 : Prop := ∀ n : ℕ, 0 < n → n ≤ 200 → ∃ x y : ℤ, (n : ℤ) = |x| + |y| ∧ InA281292 (x ^ 2 + y ^ 2).toNat

/-- Open tail: the statement for every `n > 200`. -/
def H2 : Prop := ∀ n : ℕ, 200 < n → ∃ x y : ℤ, (n : ℤ) = |x| + |y| ∧ InA281292 (x ^ 2 + y ^ 2).toNat

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a281292.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 200
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a281292_R1
