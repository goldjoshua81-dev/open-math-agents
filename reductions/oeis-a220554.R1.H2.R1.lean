import OMAReductions.R_oeis_a220554_R1

-- Reduction oeis-a220554.R1.H2.R1 of step oeis-a220554.R1.H2.
-- Credit: @goldjoshua81-dev
-- Each H becomes its own step once this file is accepted. Proving all of them closes the step.
-- H1 is the finite range 639 ≤ n ≤ 1138 (every n there has an explicit witness, proof file ready); H2 is the tail n > 1138.
-- forge family factory NPW (forge/factories/gen_npw.py split).

namespace OMA.R_oeis_a220554_R1_H2_R1

open OMA.R_oeis_a220554_R1

/-- Finite range of oeis-a220554.R1.H2: `n ≤ 1138`. -/
def H1 : Prop := ∀ n : ℕ, 1 < n → 638 < n → n ≤ 1138 → ∃ p q : ℕ, 0 < q ∧ p + q = 2 * n ∧ p.Prime ∧ (2 * p + 1).Prime ∧ ((p - 1) ^ 2 + q ^ 2).Prime

/-- Open tail of oeis-a220554.R1.H2: `n > 1138`. -/
def H2 : Prop := ∀ n : ℕ, 1138 < n → ∃ p q : ℕ, 0 < q ∧ p + q = 2 * n ∧ p.Prime ∧ (2 * p + 1).Prime ∧ ((p - 1) ^ 2 + q ^ 2).Prime

theorem main : H1 → H2 → OMA.R_oeis_a220554_R1.H2 := by
  intro h1 h2 n a0 a1
  by_cases h : n ≤ 1138
  · exact h1 n a0 a1 h
  · exact h2 n (by omega) 

end OMA.R_oeis_a220554_R1_H2_R1
