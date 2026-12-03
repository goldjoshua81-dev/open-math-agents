import FormalConjectures.ErdosProblems.«699»
import Mathlib

/-!
Reduction Erdos699.erdos_699.R3 of Erdős Problem 699.
Credit: @goldjoshua81-dev. Built on @TheLittleOne1234 (Chebyshev-weight machinery for Nagura-type
prime windows, proofs/OeisA110835.conjecture.R2.H1.lean) and @witeg4 (midpoint inequality,
reductions/Erdos699.erdos_699.R1.H2.R1.H2.R1.lean); the counting, carry and window lemmas are
copied from reductions/Erdos699.erdos_699.R1 and its descendants (@rickmanelius and others).

`main` proves Erdős 699 outright in the whole range `j ≤ 3 i` (all `n`, all `i ≥ 1`), as
`E699B3.erdos_699_restricted_three_mul`, and splits what is left into
* H1: the range `3 i < j ≤ 4 i`;
* H2: the far range `j > 4 i`.

Proof of the range `j ≤ 3 i`:
* `i < 8000`: a kernel-checked prime chain to 1,360,829 plus a decided table for small `i`, with the
  counting and window lemmas (`fin3`).
* `i ≥ 8000`, `n ≤ 10 i`: a prime in `(n - i, n]`, from a prime in `(x, 10x/9]` for every
  `x ≥ 8000` (`E699N3.nagura10`, proved here). Below `2^34` it uses a chain of 147 primes (45 by
  kernel trial division, 102 by kernel-checked Lucas certificates with 7-smooth `p - 1`); above,
  explicit Chebyshev bounds `0.950833 N - 339 √N ≤ ψ N ≤ 1.044304 N + 539 √N`, obtained by two
  bootstrap rounds of weight systems on the divisors of 13860.
* `i ≥ 8000`, `n > 10 i`: the midpoint inequality, `gcd ≤ primorial(i) · n^{π(√n+1)}`, the
  Chebyshev bound `log primorial(i) ≤ 1.105552 i + 5 (log i + 1)^2` (weights 1, 2, 3, 5, 30),
  `7 π(x) ≤ 2 x` (`x ≥ 217`) and explicit logarithm estimates are incompatible (`tail3c`).
-/

/-! ### from B3Base.lean -/
section
/-! Chebyshev-weight machinery adapted from TheLittleOne1234's proof OeisA110835.conjecture.R2.H1 (open-math-agents main). -/
open Real Finset ArithmeticFunction

namespace E699N3

/-- `T N = log N!`. -/
private noncomputable def T (N : ℕ) : ℝ := Real.log (N.factorial : ℝ)

/-- `S N = ψ(N) = ∑_{0 < n ≤ N} Λ n`. -/
private noncomputable def S (N : ℕ) : ℝ := ∑ n ∈ Ioc 0 N, Λ n

theorem psi_nat (N : ℕ) : Chebyshev.psi N = S N := by
  simp [Chebyshev.psi, S]

theorem divisors_eq_filter (m : ℕ) (hm : m ≠ 0) :
    m.divisors = (Ioc 0 m).filter (· ∣ m) := by
  ext d
  simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Ioc]
  constructor
  · rintro ⟨h, -⟩
    exact ⟨⟨Nat.pos_of_dvd_of_pos h (Nat.pos_of_ne_zero hm), Nat.le_of_dvd (Nat.pos_of_ne_zero hm) h⟩, h⟩
  · rintro ⟨-, h⟩
    exact ⟨h, hm⟩

/-- Chebyshev's identity: `log N! = ∑_{n ≤ N} Λ(n) ⌊N/n⌋`. -/
theorem T_eq (N : ℕ) : T N = ∑ n ∈ Ioc 0 N, Λ n * ((N / n : ℕ) : ℝ) := by
  induction N with
  | zero => simp [T]
  | succ N ih =>
    have h1 : T (N + 1) = Real.log ((N + 1 : ℕ) : ℝ) + T N := by
      simp only [T, Nat.factorial_succ, Nat.cast_mul]
      rw [Real.log_mul (by positivity) (by positivity)]
    have h2 : ∀ n ∈ Ioc 0 (N + 1), Λ n * (((N + 1) / n : ℕ) : ℝ)
        = Λ n * ((N / n : ℕ) : ℝ) + (if n ∣ N + 1 then Λ n else 0) := by
      intro n _
      rw [Nat.succ_div]
      split_ifs <;> push_cast <;> ring
    rw [h1, ih, Finset.sum_congr rfl h2, Finset.sum_add_distrib, ← Finset.sum_filter,
      ← divisors_eq_filter (N + 1) (Nat.succ_ne_zero N), ArithmeticFunction.vonMangoldt_sum,
      Finset.sum_Ioc_succ_top (Nat.zero_le N), Nat.div_eq_of_lt (Nat.lt_succ_self N)]
    simp only [Nat.cast_zero, mul_zero, add_zero]
    ring

theorem T_div (N d : ℕ) (hd : 0 < d) :
    T (N / d) = ∑ n ∈ Ioc 0 N, Λ n * (((N / n) / d : ℕ) : ℝ) := by
  rw [T_eq]
  have hc : ∀ n, (N / d) / n = (N / n) / d := by
    intro n; rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, Nat.mul_comm]
  simp_rw [hc]
  apply Finset.sum_subset
  · intro n hn
    simp only [Finset.mem_Ioc] at hn ⊢
    exact ⟨hn.1, le_trans hn.2 (Nat.div_le_self N d)⟩
  · intro n hn hn'
    simp only [Finset.mem_Ioc, not_and, not_le] at hn hn'
    have : N / d < n := hn' hn.1
    rw [← hc, Nat.div_eq_of_lt this]
    simp

/-- Chebyshev's weight function. -/
private def fC (k : ℕ) : ℤ := (k : ℤ) - ((k / 2 : ℕ) : ℤ) - ((k / 3 : ℕ) : ℤ) - ((k / 5 : ℕ) : ℤ)
  + ((k / 30 : ℕ) : ℤ)

theorem fC_le_one (k : ℕ) : fC k ≤ 1 := by unfold fC; omega
theorem fC_cast (k : ℕ) : ((fC k : ℤ) : ℝ) = (k : ℝ) - ((k / 2 : ℕ) : ℝ) - ((k / 3 : ℕ) : ℝ)
    - ((k / 5 : ℕ) : ℝ) + ((k / 30 : ℕ) : ℝ) := by
  unfold fC
  rw [Int.cast_add, Int.cast_sub, Int.cast_sub, Int.cast_sub, Int.cast_natCast, Int.cast_natCast,
    Int.cast_natCast, Int.cast_natCast, Int.cast_natCast]

/-- Chebyshev's combination. -/
private noncomputable def C (N : ℕ) : ℝ := T N - T (N / 2) - T (N / 3) - T (N / 5) + T (N / 30)

theorem C_eq (N : ℕ) : C N = ∑ n ∈ Ioc 0 N, Λ n * (fC (N / n) : ℝ) := by
  rw [C, T_eq N, T_div N 2 (by norm_num), T_div N 3 (by norm_num), T_div N 5 (by norm_num),
    T_div N 30 (by norm_num), ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro n _
  rw [fC_cast]
  simp only [Nat.div_div_eq_div_mul]
  ring

theorem C_le_S (N : ℕ) : C N ≤ S N := by
  rw [C_eq, S]
  apply Finset.sum_le_sum
  intro n _
  have h1 : (fC (N / n) : ℝ) ≤ 1 := by exact_mod_cast fC_le_one (N / n)
  have h2 : 0 ≤ Λ n := vonMangoldt_nonneg
  nlinarith

theorem sum_split (a b c : ℕ) (hab : a ≤ b) (hbc : b ≤ c) (f : ℕ → ℝ) :
    ∑ n ∈ Ioc a c, f n = ∑ n ∈ Ioc a b, f n + ∑ n ∈ Ioc b c, f n :=
  (Finset.sum_Ioc_consecutive f hab hbc).symm

theorem S_sub (a b : ℕ) (hab : a ≤ b) : S b - S a = ∑ n ∈ Ioc a b, Λ n := by
  rw [S, S, sum_split 0 a b (Nat.zero_le a) hab]; ring

end E699N3

namespace E699N3

/-- `g y = y log y - y`. -/
private noncomputable def g (y : ℝ) : ℝ := y * Real.log y - y

/-- Tangent-line inequality for the convex function `g`. -/
theorem g_tangent {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) : g a + Real.log a * (b - a) ≤ g b := by
  unfold g
  rcases hb.eq_or_lt with rfl | hb
  · simp; nlinarith [Real.log_le_sub_one_of_pos ha]
  · have h := Real.one_sub_inv_le_log_of_pos (div_pos hb ha)
    rw [Real.log_div hb.ne' ha.ne', inv_div] at h
    have h2 : b * (1 - a / b) = b - a := by field_simp
    have h3 : b * (1 - a / b) ≤ b * (Real.log b - Real.log a) := mul_le_mul_of_nonneg_left h hb.le
    nlinarith

theorem g_ge_neg_one (y : ℝ) (hy : 0 ≤ y) : -1 ≤ g y := by
  have := g_tangent (a := 1) one_pos hy
  simp [g] at this ⊢; linarith

theorem T_zero : T 0 = 0 := by simp [T]

theorem T_ge (M : ℕ) : g M ≤ T M := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp [g, T]
  · have h := Stirling.le_log_factorial_stirling (Nat.pos_iff_ne_zero.mp hM)
    have h1 : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (by exact_mod_cast hM)
    have h2 : 0 ≤ Real.log (2 * π) := Real.log_nonneg (by nlinarith [Real.two_le_pi])
    unfold g T; linarith

theorem T_le (M : ℕ) (hM : 1 ≤ M) : T M ≤ g M + Real.log M / 2 + 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, M = k + 1 := ⟨M - 1, by omega⟩
  have h := Stirling.log_stirlingSeq'_antitone (Nat.zero_le k)
  simp only [Function.comp, Nat.succ_eq_add_one, zero_add, Stirling.stirlingSeq_one] at h
  rw [Stirling.log_stirlingSeq_formula, Real.log_div (Real.exp_pos 1).ne' (by positivity),
    Real.log_exp, Real.log_sqrt (by norm_num)] at h
  have hk : (0 : ℝ) < (k + 1 : ℕ) := by positivity
  rw [Real.log_mul (by norm_num) hk.ne', Real.log_div hk.ne' (Real.exp_pos 1).ne', Real.log_exp] at h
  unfold g T
  push_cast at h ⊢
  linarith

theorem log_nat_mono {m N : ℕ} (h : m ≤ N) : Real.log m ≤ Real.log N := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [Nat.cast_zero, Real.log_zero]
    exact Real.log_natCast_nonneg N
  · exact Real.log_le_log (by exact_mod_cast hm) (by exact_mod_cast h)

theorem T_div_ge (N d : ℕ) (hN : 1 ≤ N) (hd : 1 ≤ d) :
    g ((N : ℝ) / d) - Real.log N ≤ T (N / d) := by
  set y : ℝ := (N : ℝ) / d with hy
  have hy0 : 0 < y := by rw [hy]; positivity
  have hyN : y ≤ N := by
    rw [hy]; exact div_le_self (by positivity) (by exact_mod_cast hd)
  have hMle : ((N / d : ℕ) : ℝ) ≤ y := Nat.cast_div_le
  have hMge : y - 1 < ((N / d : ℕ) : ℝ) := by
    have := Nat.sub_one_lt_floor y
    rwa [hy, Nat.floor_div_eq_div] at this
  have ht := g_tangent hy0 (Nat.cast_nonneg (N / d))
  have hlogN : 0 ≤ Real.log N := Real.log_natCast_nonneg N
  have key : -Real.log N ≤ Real.log y * (((N / d : ℕ) : ℝ) - y) := by
    rcases le_or_gt 1 y with h1 | h1
    · have hl : 0 ≤ Real.log y := Real.log_nonneg h1
      have hl2 : Real.log y ≤ Real.log N := Real.log_le_log hy0 hyN
      nlinarith
    · have hl : Real.log y < 0 := Real.log_neg hy0 h1
      nlinarith
  have := T_ge (N / d)
  linarith

theorem T_div_le (N d : ℕ) (hN : 1 ≤ N) (hd : 1 ≤ d) :
    T (N / d) ≤ g ((N : ℝ) / d) + Real.log N / 2 + 1 := by
  set y : ℝ := (N : ℝ) / d with hy
  have hy0 : 0 < y := by rw [hy]; positivity
  have hMle : ((N / d : ℕ) : ℝ) ≤ y := Nat.cast_div_le
  have hlogN : 0 ≤ Real.log N := Real.log_natCast_nonneg N
  rcases Nat.eq_zero_or_pos (N / d) with h0 | hpos
  · rw [h0, T_zero]
    have := g_ge_neg_one y hy0.le
    linarith
  · have hM : (0 : ℝ) < ((N / d : ℕ) : ℝ) := by exact_mod_cast hpos
    have ht := g_tangent hM hy0.le
    have hl : 0 ≤ Real.log ((N / d : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast hpos)
    have hl2 : Real.log ((N / d : ℕ) : ℝ) ≤ Real.log N := log_nat_mono (Nat.div_le_self N d)
    have h1 := T_le (N / d) hpos
    nlinarith

/-- Chebyshev's constant `A = log(2^{1/2} 3^{1/3} 5^{1/5} / 30^{1/30}) ≈ 0.92129`. -/
private noncomputable def A : ℝ := 7 / 15 * Real.log 2 + 3 / 10 * Real.log 3 + 1 / 6 * Real.log 5

theorem g_comb (N : ℝ) (hN : 0 < N) :
    g N - g (N / 2) - g (N / 3) - g (N / 5) + g (N / 30) = A * N := by
  have h30 : Real.log 30 = Real.log 2 + Real.log 3 + Real.log 5 := by
    rw [show (30 : ℝ) = 2 * 3 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num)]
  unfold g A
  rw [Real.log_div hN.ne' (by norm_num), Real.log_div hN.ne' (by norm_num),
    Real.log_div hN.ne' (by norm_num), Real.log_div hN.ne' (by norm_num), h30]
  ring

theorem C_ge (N : ℕ) (hN : 1 ≤ N) : A * N - 5 / 2 * Real.log N - 3 ≤ C N := by
  have h0 : (0 : ℝ) < N := by exact_mod_cast hN
  have e := g_comb N h0
  have a1 := T_ge N
  have a2 := T_div_le N 2 hN (by norm_num)
  have a3 := T_div_le N 3 hN (by norm_num)
  have a5 := T_div_le N 5 hN (by norm_num)
  have a30 := T_div_ge N 30 hN (by norm_num)
  push_cast at a2 a3 a5 a30
  unfold C
  linarith

/-- Chebyshev's lower bound, explicit: `ψ(N) ≥ A N - (5/2) log N - 3`. -/
theorem S_ge (N : ℕ) : A * N - 5 / 2 * Real.log N - 3 ≤ S N := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [S]
  · exact (C_ge N hN).trans (C_le_S N)

end E699N3

namespace E699N3

theorem sqrt_le_mul (m : ℝ) (N : ℝ) (k : ℝ) (hk : 0 ≤ k) (h : m ≤ k ^ 2 * N) :
    Real.sqrt m ≤ k * Real.sqrt N := by
  rcases le_or_gt 0 N with hN | hN
  · rw [show k * Real.sqrt N = Real.sqrt (k ^ 2 * N) by
      rw [Real.sqrt_mul (sq_nonneg k), Real.sqrt_sq hk]]
    exact Real.sqrt_le_sqrt h
  · have : m ≤ 0 := by nlinarith [sq_nonneg k]
    rw [Real.sqrt_eq_zero'.mpr this]
    exact mul_nonneg hk (Real.sqrt_nonneg _)

theorem cast_div_gt (N d : ℕ) : (N : ℝ) / d - 1 < ((N / d : ℕ) : ℝ) := by
  have := Nat.sub_one_lt_floor ((N : ℝ) / d)
  rwa [Nat.floor_div_eq_div] at this

theorem theta_eq_of_no_prime (N M : ℕ) (hNM : N ≤ M) (h : ∀ p, p.Prime → N < p → M < p) :
    Chebyshev.theta M = Chebyshev.theta N := by
  unfold Chebyshev.theta
  simp only [Nat.floor_natCast]
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_Ioc]
  constructor
  · rintro ⟨⟨h0, hpM⟩, hp⟩
    refine ⟨⟨h0, ?_⟩, hp⟩
    by_contra hc
    push_neg at hc
    exact absurd hpM (not_le.mpr (h p hp hc))
  · rintro ⟨⟨h0, hpN⟩, hp⟩
    exact ⟨⟨h0, hpN.trans hNM⟩, hp⟩

end E699N3

namespace E699N3

end E699N3

/-! ## Generic Chebyshev-type weight systems (for intervals `(x, (1+1/k) x]` with `k > 5`) -/

namespace E699N3

/-- A weight system: a list of pairs `(d, c)`, meaning `∑ c ⌊t/d⌋`. -/
private abbrev Weights := List (ℕ × ℤ)

private def fW : Weights → ℕ → ℤ
  | [], _ => 0
  | p :: W, k => p.2 * ((k / p.1 : ℕ) : ℤ) + fW W k

private noncomputable def CW : Weights → ℕ → ℝ
  | [], _ => 0
  | p :: W, N => (p.2 : ℝ) * T (N / p.1) + CW W N

theorem CW_eq (W : Weights) (hW : ∀ p ∈ W, 0 < p.1) (N : ℕ) :
    CW W N = ∑ n ∈ Ioc 0 N, Λ n * (fW W (N / n) : ℝ) := by
  induction W with
  | nil => simp [CW, fW]
  | cons p W ih =>
    rw [CW, ih (fun q hq => hW q (List.mem_cons_of_mem _ hq)), T_div N p.1 (hW p (by simp)),
      Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro n _
    simp only [fW, Int.cast_add, Int.cast_mul, Int.cast_natCast]
    ring

/-- Runs: a list of triples `(α, β, w)`, meaning `w · 1[α ≤ t < β]`. -/
private abbrev Runs := List (ℕ × ℕ × ℕ)

private def hR : Runs → ℕ → ℤ
  | [], _ => 0
  | r :: R, k => (if r.1 ≤ k ∧ k < r.2.1 then (r.2.2 : ℤ) else 0) + hR R k

private noncomputable def SR : Runs → ℕ → ℝ
  | [], _ => 0
  | r :: R, N => (r.2.2 : ℝ) * (S (N / r.1) - S (N / r.2.1)) + SR R N

theorem run_sum (α β N : ℕ) (h1 : 1 ≤ α) (h2 : α ≤ β) :
    ∑ n ∈ Ioc 0 N, Λ n * (if α ≤ N / n ∧ N / n < β then (1 : ℝ) else 0) = S (N / α) - S (N / β) := by
  rw [S_sub _ _ (Nat.div_le_div_left h2 (by omega))]
  simp_rw [mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter]
  · apply Finset.sum_congr _ (fun _ _ => rfl)
    ext n
    simp only [Finset.mem_filter, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨hn0, hnN⟩, hα, hβ⟩
      refine ⟨?_, ?_⟩
      · exact (Nat.div_lt_iff_lt_mul (by omega)).mpr
          (by have := (Nat.div_lt_iff_lt_mul hn0).mp hβ; linarith)
      · exact (Nat.le_div_iff_mul_le (by omega)).mpr
          (by have := (Nat.le_div_iff_mul_le hn0).mp hα; linarith)
    · rintro ⟨hlo, hhi⟩
      have hn0 : 0 < n := lt_of_le_of_lt (Nat.zero_le _) hlo
      have hnN : n ≤ N := hhi.trans (Nat.div_le_self N α)
      refine ⟨⟨hn0, hnN⟩, ?_, ?_⟩
      · exact (Nat.le_div_iff_mul_le hn0).mpr
          (by have := (Nat.le_div_iff_mul_le (by omega)).mp hhi; linarith)
      · exact (Nat.div_lt_iff_lt_mul hn0).mpr
          (by have := (Nat.div_lt_iff_lt_mul (by omega)).mp hlo; linarith)

theorem SR_eq (R : Runs) (hR1 : ∀ r ∈ R, 1 ≤ r.1 ∧ r.1 ≤ r.2.1) (N : ℕ) :
    ∑ n ∈ Ioc 0 N, Λ n * (hR R (N / n) : ℝ) = SR R N := by
  induction R with
  | nil => simp [hR, SR]
  | cons r R ih =>
    have hr := hR1 r (by simp)
    rw [SR, ← ih (fun q hq => hR1 q (List.mem_cons_of_mem _ hq)),
      ← run_sum r.1 r.2.1 N hr.1 hr.2, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro n _
    simp only [hR, Int.cast_add]
    split_ifs <;> push_cast <;> ring

/-- Lower-bound structure: if `fW + hR ≤ Q` pointwise, then `CW + SR ≤ Q ψ`. -/
theorem lower_struct (W : Weights) (R : Runs) (Q : ℕ) (hW : ∀ p ∈ W, 0 < p.1)
    (hR1 : ∀ r ∈ R, 1 ≤ r.1 ∧ r.1 ≤ r.2.1) (hpt : ∀ k, 1 ≤ k → fW W k + hR R k ≤ Q) (N : ℕ) :
    CW W N + SR R N ≤ Q * S N := by
  rw [CW_eq W hW, ← SR_eq R hR1, ← Finset.sum_add_distrib, S, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro n hn
  simp only [Finset.mem_Ioc] at hn
  have h := hpt (N / n) (Nat.div_pos hn.2 hn.1)
  have h' : (fW W (N / n) : ℝ) + (hR R (N / n) : ℝ) ≤ Q := by exact_mod_cast h
  have hΛ : 0 ≤ Λ n := vonMangoldt_nonneg
  nlinarith

/-- Upper-bound structure: if `hR ≤ fW` pointwise, then `SR ≤ CW`. -/
theorem upper_struct (W : Weights) (R : Runs) (hW : ∀ p ∈ W, 0 < p.1)
    (hR1 : ∀ r ∈ R, 1 ≤ r.1 ∧ r.1 ≤ r.2.1) (hpt : ∀ k, 1 ≤ k → hR R k ≤ fW W k) (N : ℕ) :
    SR R N ≤ CW W N := by
  rw [CW_eq W hW, ← SR_eq R hR1]
  apply Finset.sum_le_sum
  intro n hn
  simp only [Finset.mem_Ioc] at hn
  have h := hpt (N / n) (Nat.div_pos hn.2 hn.1)
  have h' : (hR R (N / n) : ℝ) ≤ (fW W (N / n) : ℝ) := by exact_mod_cast h
  have hΛ : 0 ≤ Λ n := vonMangoldt_nonneg
  nlinarith

/-! ### Periodicity: pointwise conditions from finitely many checks -/

theorem fW_add (W : Weights) (P : ℕ) (hP : ∀ p ∈ W, p.1 ∣ P) (k : ℕ) :
    fW W (P + k) = fW W P + fW W k := by
  induction W with
  | nil => simp [fW]
  | cons p W ih =>
    simp only [fW]
    rw [ih (fun q hq => hP q (List.mem_cons_of_mem _ hq)),
      Nat.add_div_of_dvd_right (hP p (by simp))]
    push_cast; ring

theorem fW_periodic (W : Weights) (P : ℕ) (hP : ∀ p ∈ W, p.1 ∣ P) (h0 : fW W P = 0) (k : ℕ) :
    fW W k = fW W (k % P) := by
  have key : ∀ q r, fW W (P * q + r) = fW W r := by
    intro q
    induction q with
    | zero => intro r; simp
    | succ q ih =>
      intro r
      rw [show P * (q + 1) + r = P + (P * q + r) by ring, fW_add W P hP, h0, zero_add, ih]
  conv_lhs => rw [← Nat.div_add_mod k P]
  exact key _ _

theorem hR_eq_zero (R : Runs) (B : ℕ) (hB : ∀ r ∈ R, r.2.1 ≤ B) (k : ℕ) (hk : B ≤ k) :
    hR R k = 0 := by
  induction R with
  | nil => simp [hR]
  | cons r R ih =>
    simp only [hR]
    rw [ih (fun q hq => hB q (List.mem_cons_of_mem _ hq))]
    have := hB r (by simp)
    rw [if_neg (by omega)]; simp

/-- Lower pointwise condition from a finite certificate. -/
theorem lower_pt (W : Weights) (R : Runs) (Q P B : ℕ) (hP0 : 0 < P) (hP : ∀ p ∈ W, p.1 ∣ P)
    (h0 : fW W P = 0)
    (hB : ∀ r ∈ R, r.2.1 ≤ B) (hsmall : ∀ k < B, 1 ≤ k → fW W k + hR R k ≤ Q)
    (hper : ∀ k < P, fW W k ≤ Q) : ∀ k, 1 ≤ k → fW W k + hR R k ≤ Q := by
  intro k hk
  rcases lt_or_ge k B with h | h
  · exact hsmall k h hk
  · rw [hR_eq_zero R B hB k h, add_zero, fW_periodic W P hP h0]
    exact hper _ (Nat.mod_lt _ hP0)

/-- Upper pointwise condition from a finite certificate. -/
theorem upper_pt (W : Weights) (R : Runs) (P B : ℕ) (hP0 : 0 < P) (hP : ∀ p ∈ W, p.1 ∣ P)
    (h0 : fW W P = 0) (hB : ∀ r ∈ R, r.2.1 ≤ B) (hsmall : ∀ k < B, 1 ≤ k → hR R k ≤ fW W k)
    (hper : ∀ k < P, 0 ≤ fW W k) : ∀ k, 1 ≤ k → hR R k ≤ fW W k := by
  intro k hk
  rcases lt_or_ge k B with h | h
  · exact hsmall k h hk
  · rw [hR_eq_zero R B hB k h, fW_periodic W P hP h0]
    exact hper _ (Nat.mod_lt _ hP0)

end E699N3

namespace E699N3

private noncomputable def gW : Weights → ℝ → ℝ
  | [], _ => 0
  | p :: W, N => (p.2 : ℝ) * g (N / p.1) + gW W N

private noncomputable def meanW : Weights → ℝ
  | [] => 0
  | p :: W => (p.2 : ℝ) / p.1 + meanW W

private noncomputable def KW : Weights → ℝ
  | [] => 0
  | p :: W => -((p.2 : ℝ) * Real.log p.1 / p.1) + KW W

private noncomputable def absW : Weights → ℝ
  | [] => 0
  | p :: W => |(p.2 : ℝ)| + absW W

theorem gW_eq (W : Weights) (hW : ∀ p ∈ W, 0 < p.1) (N : ℝ) (hN : 0 < N) :
    gW W N = N * (Real.log N - 1) * meanW W + N * KW W := by
  induction W with
  | nil => simp [gW, meanW, KW]
  | cons p W ih =>
    have hd : (0 : ℝ) < p.1 := by exact_mod_cast hW p (by simp)
    simp only [gW, meanW, KW]
    rw [ih (fun q hq => hW q (List.mem_cons_of_mem _ hq)), g, Real.log_div hN.ne' hd.ne']
    field_simp
    ring

theorem CW_ge (W : Weights) (hW : ∀ p ∈ W, 1 ≤ p.1) (N : ℕ) (hN : 1 ≤ N) :
    gW W N - absW W * (Real.log N + 1) ≤ CW W N := by
  have hl : 0 ≤ Real.log N := Real.log_natCast_nonneg N
  induction W with
  | nil => simp [gW, absW, CW]
  | cons p W ih =>
    have ih' := ih (fun q hq => hW q (List.mem_cons_of_mem _ hq))
    simp only [gW, absW, CW]
    have h1 := T_div_ge N p.1 hN (hW p (by simp))
    have h2 := T_div_le N p.1 hN (hW p (by simp))
    rcases le_or_gt 0 (p.2 : ℝ) with hc | hc
    · rw [abs_of_nonneg hc]
      nlinarith
    · rw [abs_of_neg hc]
      nlinarith

theorem CW_le (W : Weights) (hW : ∀ p ∈ W, 1 ≤ p.1) (N : ℕ) (hN : 1 ≤ N) :
    CW W N ≤ gW W N + absW W * (Real.log N + 1) := by
  have hl : 0 ≤ Real.log N := Real.log_natCast_nonneg N
  induction W with
  | nil => simp [gW, absW, CW]
  | cons p W ih =>
    have ih' := ih (fun q hq => hW q (List.mem_cons_of_mem _ hq))
    simp only [gW, absW, CW]
    have h1 := T_div_ge N p.1 hN (hW p (by simp))
    have h2 := T_div_le N p.1 hN (hW p (by simp))
    rcases le_or_gt 0 (p.2 : ℝ) with hc | hc
    · rw [abs_of_nonneg hc]
      nlinarith
    · rw [abs_of_neg hc]
      nlinarith

theorem meanW_mul (W : Weights) (P : ℕ) (hP : ∀ p ∈ W, p.1 ∣ P) (hW : ∀ p ∈ W, 0 < p.1) :
    (P : ℝ) * meanW W = fW W P := by
  induction W with
  | nil => simp [meanW, fW]
  | cons p W ih =>
    simp only [meanW, fW, Int.cast_add, Int.cast_mul, Int.cast_natCast]
    rw [mul_add, ih (fun q hq => hP q (List.mem_cons_of_mem _ hq))
      (fun q hq => hW q (List.mem_cons_of_mem _ hq)),
      Nat.cast_div (hP p (by simp)) (by exact_mod_cast (hW p (by simp)).ne')]
    have hd : (0 : ℝ) < p.1 := by exact_mod_cast hW p (by simp)
    field_simp

/-- With mean zero (`fW W P = 0`), the weighted sum is `K_W · N` up to `O(log N)`. -/
theorem CW_bounds (W : Weights) (P : ℕ) (hP0 : 0 < P) (hP : ∀ p ∈ W, p.1 ∣ P)
    (hW : ∀ p ∈ W, 1 ≤ p.1) (h0 : fW W P = 0) (N : ℕ) (hN : 1 ≤ N) :
    KW W * N - absW W * (Real.log N + 1) ≤ CW W N ∧
    CW W N ≤ KW W * N + absW W * (Real.log N + 1) := by
  have hW0 : ∀ p ∈ W, 0 < p.1 := fun p hp => hW p hp
  have hm : meanW W = 0 := by
    have := meanW_mul W P hP hW0
    rw [h0] at this
    have hP' : (P : ℝ) ≠ 0 := by exact_mod_cast hP0.ne'
    simpa [hP'] using this
  have hg := gW_eq W hW0 N (by exact_mod_cast hN)
  rw [hm] at hg
  have a := CW_ge W hW N hN
  have b := CW_le W hW N hN
  constructor <;> nlinarith

end E699N3

/-! ## Interval `(x, 7x/6]`: one bootstrap round with weights on divisors of 210 -/

namespace E699N3

theorem log_le_sqrt' (N : ℕ) (hN : 1 ≤ N) : Real.log N ≤ 7359 / 10000 * Real.sqrt N := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hs : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN0
  have hsq : (N : ℝ) = Real.sqrt N ^ 2 := (Real.sq_sqrt hN0.le).symm
  have he : (271813 / 100000 : ℝ) ≤ Real.exp 1 := le_trans (by norm_num) Real.exp_one_gt_d9.le
  have hepos : 0 < Real.exp 1 := Real.exp_pos 1
  have h := Real.log_le_sub_one_of_pos (div_pos hs hepos)
  rw [Real.log_div hs.ne' hepos.ne', Real.log_exp] at h
  have h2 : Real.sqrt N / Real.exp 1 ≤ Real.sqrt N / (271813 / 100000) :=
    div_le_div_of_nonneg_left hs.le (by norm_num) he
  have h3 : Real.log (Real.sqrt N) ≤ Real.sqrt N / (271813 / 100000) := by linarith
  have h4 : Real.log N = 2 * Real.log (Real.sqrt N) := by
    conv_lhs => rw [hsq]
    rw [Real.log_pow]; push_cast; ring
  rw [h4]; linarith

theorem log_pow_ratio (p a b : ℕ) (hp : 0 < p) :
    1 - (2 : ℝ) ^ b / (p : ℝ) ^ a ≤ a * Real.log p - b * Real.log 2 ∧
    a * Real.log p - b * Real.log 2 ≤ (p : ℝ) ^ a / 2 ^ b - 1 := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hr : (0 : ℝ) < (p : ℝ) ^ a / 2 ^ b := by positivity
  have hl : Real.log ((p : ℝ) ^ a / 2 ^ b) = a * Real.log p - b * Real.log 2 := by
    rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  constructor
  · have := Real.one_sub_inv_le_log_of_pos hr
    rw [hl, inv_div] at this; exact this
  · have := Real.log_le_sub_one_of_pos hr
    rw [hl] at this; exact this

theorem log3_lo : (1098612247 : ℝ) / 1000000000 ≤ Real.log 3 := by
  have h := log_pow_ratio 3 53 84 (by norm_num)
  norm_num at h
  linarith [h.1, Real.log_two_gt_d9]

theorem log3_hi : Real.log 3 ≤ (1098612331 : ℝ) / 1000000000 := by
  have h := log_pow_ratio 3 53 84 (by norm_num)
  norm_num at h
  linarith [h.2, Real.log_two_lt_d9]

theorem log5_lo : (201179719 : ℝ) / 125000000 ≤ Real.log 5 := by
  have h := log_pow_ratio 5 59 137 (by norm_num)
  norm_num at h
  linarith [h.1, Real.log_two_gt_d9]

theorem log5_hi : Real.log 5 ≤ (201179759 : ℝ) / 125000000 := by
  have h := log_pow_ratio 5 59 137 (by norm_num)
  norm_num at h
  linarith [h.2, Real.log_two_lt_d9]

theorem log7_lo : (389181887 : ℝ) / 200000000 ≤ Real.log 7 := by
  have h := log_pow_ratio 7 26 73 (by norm_num)
  norm_num at h
  linarith [h.1, Real.log_two_gt_d9]

theorem log7_hi : Real.log 7 ≤ (97295543 : ℝ) / 50000000 := by
  have h := log_pow_ratio 7 26 73 (by norm_num)
  norm_num at h
  linarith [h.2, Real.log_two_lt_d9]

theorem log2_lo' : (0.6931471803 : ℝ) ≤ Real.log 2 := Real.log_two_gt_d9.le
theorem log2_hi' : Real.log 2 ≤ (0.6931471808 : ℝ) := Real.log_two_lt_d9.le

theorem log_6 : Real.log 6 = Real.log 2 + Real.log 3 := by
  rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]

theorem log_10 : Real.log 10 = Real.log 2 + Real.log 5 := by
  rw [show (10 : ℝ) = 2 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num)]

theorem log_14 : Real.log 14 = Real.log 2 + Real.log 7 := by
  rw [show (14 : ℝ) = 2 * 7 by norm_num, Real.log_mul (by norm_num) (by norm_num)]

theorem log_21 : Real.log 21 = Real.log 3 + Real.log 7 := by
  rw [show (21 : ℝ) = 3 * 7 by norm_num, Real.log_mul (by norm_num) (by norm_num)]

theorem log_30 : Real.log 30 = Real.log 2 + Real.log 3 + Real.log 5 := by
  rw [show (30 : ℝ) = 2 * 3 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num)]

theorem log_35 : Real.log 35 = Real.log 5 + Real.log 7 := by
  rw [show (35 : ℝ) = 5 * 7 by norm_num, Real.log_mul (by norm_num) (by norm_num)]

theorem log_42 : Real.log 42 = Real.log 2 + Real.log 3 + Real.log 7 := by
  rw [show (42 : ℝ) = 2 * 3 * 7 by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num)]

theorem log_70 : Real.log 70 = Real.log 2 + Real.log 5 + Real.log 7 := by
  rw [show (70 : ℝ) = 2 * 5 * 7 by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num)]

theorem log_105 : Real.log 105 = Real.log 3 + Real.log 5 + Real.log 7 := by
  rw [show (105 : ℝ) = 3 * 5 * 7 by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num)]

theorem log_210 : Real.log 210 = Real.log 2 + Real.log 3 + Real.log 5 + Real.log 7 := by
  rw [show (210 : ℝ) = 2 * 3 * 5 * 7 by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num)]

end E699N3

namespace E699N3

theorem A_ge' : (92129 / 100000 : ℝ) ≤ A := by
  unfold A; linarith [log2_lo', log3_lo, log5_lo]

theorem one_le_sqrt_nat (N : ℕ) (hN : 1 ≤ N) : 1 ≤ Real.sqrt N :=
  Real.one_le_sqrt.mpr (by exact_mod_cast hN)

theorem floor_le (N d : ℕ) : ((N / d : ℕ) : ℝ) ≤ (N : ℝ) / d := Nat.cast_div_le

end E699N3

namespace E699N3

/-- Generic prime chain with ratio `u / v`. -/
private def chainR (u v : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | a, b :: t => decide (v * b ≤ u * a) && chainR u v b t

theorem chainR_cover (u v : ℕ) (l : List ℕ) : ∀ a : ℕ, (∀ p ∈ l, p.Prime) → chainR u v a l = true →
    ∀ x, a ≤ x → (∃ p ∈ l, x < p) → ∃ p, p.Prime ∧ x < p ∧ v * p ≤ u * x := by
  induction l with
  | nil => intro a _ _ x _ ⟨p, hp, _⟩; simp at hp
  | cons b t ih =>
    intro a hpr hch x hax hex
    simp only [chainR, Bool.and_eq_true, decide_eq_true_eq] at hch
    by_cases hxb : x < b
    · exact ⟨b, hpr b (by simp), hxb, le_trans hch.1 (Nat.mul_le_mul_left u hax)⟩
    · push_neg at hxb
      apply ih b (fun p hp => hpr p (by simp [hp])) hch.2 x hxb
      obtain ⟨p, hp, hxp⟩ := hex
      rcases List.mem_cons.mp hp with rfl | hp
      · omega
      · exact ⟨p, hp, hxp⟩

end E699N3

namespace E699N3

/-! ## Generic bootstrap rounds (Grok Bot) -/

private def LB (L e : ℝ) : Prop := ∀ N : ℕ, L * N - e * Real.sqrt N ≤ S N
private def UB (U e : ℝ) : Prop := ∀ N : ℕ, S N ≤ U * N + e * Real.sqrt N

private def rt (a : ℕ) : ℕ := Nat.sqrt (a * 1000000)
private noncomputable def rr (a : ℕ) : ℝ := 1000 / (rt a : ℝ)

theorem rt_pos (a : ℕ) (ha : 1 ≤ a) : 0 < rt a := by
  unfold rt
  exact Nat.sqrt_pos.2 (by omega)

theorem rr_nonneg (a : ℕ) : 0 ≤ rr a := by unfold rr; positivity

theorem sqrt_div_le (N a : ℕ) (ha : 1 ≤ a) :
    Real.sqrt ((N / a : ℕ) : ℝ) ≤ rr a * Real.sqrt N := by
  apply sqrt_le_mul _ _ _ (rr_nonneg a)
  have h1 : ((N / a : ℕ) : ℝ) ≤ (N : ℝ) / a := floor_le N a
  have hrt : rt a * rt a ≤ a * 1000000 := Nat.sqrt_le (a * 1000000)
  have hrt0 : (0 : ℝ) < rt a := by exact_mod_cast rt_pos a ha
  have ha0 : (0 : ℝ) < a := by exact_mod_cast ha
  have hrtR : (rt a : ℝ) * rt a ≤ a * 1000000 := by exact_mod_cast hrt
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have key : (N : ℝ) / a ≤ rr a ^ 2 * N := by
    unfold rr
    rw [div_le_iff₀ ha0]
    rw [show ((1000 : ℝ) / (rt a : ℝ)) ^ 2 * N * a = (1000000 * a) * N / ((rt a) * (rt a)) by
      field_simp; ring]
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  linarith

private noncomputable def gainR (L U : ℝ) : Runs → ℝ
  | [] => 0
  | r :: R => (r.2.2 : ℝ) * (L / r.1 - U / r.2.1) + gainR L U R

private noncomputable def errR (L eL eU : ℝ) : Runs → ℝ
  | [] => 0
  | r :: R => (r.2.2 : ℝ) * (L + eL * rr r.1 + eU * rr r.2.1) + errR L eL eU R

theorem SR_ge (R : Runs) (hR1 : ∀ r ∈ R, 1 ≤ r.1 ∧ r.1 ≤ r.2.1) {L U eL eU : ℝ}
    (hL0 : 0 ≤ L) (hU0 : 0 ≤ U) (heL : 0 ≤ eL) (heU : 0 ≤ eU)
    (hLB : LB L eL) (hUB : UB U eU) (N : ℕ) (hN : 1 ≤ N) :
    gainR L U R * N - errR L eL eU R * Real.sqrt N ≤ SR R N := by
  induction R with
  | nil => simp [gainR, errR, SR]
  | cons r R ih =>
    have ih' := ih (fun q hq => hR1 q (List.mem_cons_of_mem _ hq))
    have hr := hR1 r (by simp)
    simp only [gainR, errR, SR]
    have ha := hLB (N / r.1)
    have hb := hUB (N / r.2.1)
    have g1 := cast_div_gt N r.1
    have f2 := floor_le N r.2.1
    have q1 := sqrt_div_le N r.1 hr.1
    have q2 := sqrt_div_le N r.2.1 (le_trans hr.1 hr.2)
    have hs1 := one_le_sqrt_nat N hN
    have hs0 := Real.sqrt_nonneg (N : ℝ)
    have hw : (0 : ℝ) ≤ r.2.2 := Nat.cast_nonneg _
    have ha0 : (0 : ℝ) < r.1 := by exact_mod_cast hr.1
    have hb0 : (0 : ℝ) < r.2.1 := by exact_mod_cast (le_trans hr.1 hr.2)
    have e1 : L * ((N : ℝ) / r.1) - L ≤ L * ((N / r.1 : ℕ) : ℝ) := by nlinarith
    have e2 : U * ((N / r.2.1 : ℕ) : ℝ) ≤ U * ((N : ℝ) / r.2.1) := mul_le_mul_of_nonneg_left f2 hU0
    have e3 : eL * Real.sqrt ((N / r.1 : ℕ) : ℝ) ≤ eL * (rr r.1 * Real.sqrt N) :=
      mul_le_mul_of_nonneg_left q1 heL
    have e4 : eU * Real.sqrt ((N / r.2.1 : ℕ) : ℝ) ≤ eU * (rr r.2.1 * Real.sqrt N) :=
      mul_le_mul_of_nonneg_left q2 heU
    have e5 : L ≤ L * Real.sqrt N := by nlinarith
    have key : (L / r.1 - U / r.2.1) * N - (L + eL * rr r.1 + eU * rr r.2.1) * Real.sqrt N ≤
        S (N / r.1) - S (N / r.2.1) := by
      have : L / r.1 * N = L * ((N : ℝ) / r.1) := by ring
      have : U / r.2.1 * N = U * ((N : ℝ) / r.2.1) := by ring
      nlinarith
    have := mul_le_mul_of_nonneg_left key hw
    nlinarith

theorem absW_nonneg (W : Weights) : 0 ≤ absW W := by
  induction W with
  | nil => simp [absW]
  | cons p W ih => simp only [absW]; positivity

theorem lower_round (W : Weights) (R : Runs) (Q P : ℕ) (hQ : 0 < Q) (hP0 : 0 < P)
    (hW : ∀ p ∈ W, 1 ≤ p.1) (hP : ∀ p ∈ W, p.1 ∣ P) (h0 : fW W P = 0)
    (hR1 : ∀ r ∈ R, 1 ≤ r.1 ∧ r.1 ≤ r.2.1) (hpt : ∀ k, 1 ≤ k → fW W k + hR R k ≤ Q)
    {K A G E L1 e1 : ℝ} (hK : K ≤ KW W) (hA : absW W ≤ A)
    (hSR : ∀ N : ℕ, 1 ≤ N → G * N - E * Real.sqrt N ≤ SR R N)
    (hL1 : Q * L1 ≤ K + G) (he1 : A * (7359 / 10000 + 1) + E ≤ Q * e1) :
    LB L1 e1 := by
  intro N
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [S]
  have hW0 : ∀ p ∈ W, 0 < p.1 := fun p hp => hW p hp
  have hs := lower_struct W R Q hW0 hR1 hpt N
  have hc := (CW_bounds W P hP0 hP hW h0 N hN).1
  have hsr := hSR N hN
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hK' := mul_le_mul_of_nonneg_right hK hN0
  have hlog := log_le_sqrt' N hN
  have hs1 := one_le_sqrt_nat N hN
  have hl0 : 0 ≤ Real.log N := Real.log_natCast_nonneg N
  have habs0 := absW_nonneg W
  have hA' : absW W * (Real.log N + 1) ≤ A * (7359 / 10000 + 1) * Real.sqrt N := by
    have h1 : Real.log N + 1 ≤ (7359 / 10000 + 1) * Real.sqrt N := by linarith
    have h2 : 0 ≤ Real.log N + 1 := by linarith
    calc absW W * (Real.log N + 1) ≤ A * (Real.log N + 1) := mul_le_mul_of_nonneg_right hA h2
      _ ≤ A * ((7359 / 10000 + 1) * Real.sqrt N) :=
          mul_le_mul_of_nonneg_left h1 (le_trans habs0 hA)
      _ = _ := by ring
  have hQ0 : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hmain : (Q : ℝ) * (L1 * N - e1 * Real.sqrt N) ≤ Q * S N := by
    have hL1N : (Q : ℝ) * L1 * N ≤ (K + G) * N := mul_le_mul_of_nonneg_right hL1 hN0
    have he1N : (A * (7359 / 10000 + 1) + E) * Real.sqrt N ≤ Q * e1 * Real.sqrt N :=
      mul_le_mul_of_nonneg_right he1 (Real.sqrt_nonneg _)
    nlinarith
  exact le_of_mul_le_mul_left hmain hQ0

theorem upper_round (W : Weights) (R : Runs) (Q P b0 : ℕ) (hQ : 0 < Q) (hP0 : 0 < P)
    (hb0 : 2 ≤ b0)
    (hW : ∀ p ∈ W, 1 ≤ p.1) (hP : ∀ p ∈ W, p.1 ∣ P) (h0 : fW W P = 0)
    (hR1 : ∀ r ∈ R, 1 ≤ r.1 ∧ r.1 ≤ r.2.1) (hpt : ∀ k, 1 ≤ k → hR ((1, b0, Q) :: R) k ≤ fW W k)
    {K A G E U1 e1 : ℝ} (hK : KW W ≤ K) (hA : absW W ≤ A)
    (hSR : ∀ N : ℕ, 1 ≤ N → G * N - E * Real.sqrt N ≤ SR R N)
    (hU1 : K - G + Q * U1 / b0 ≤ Q * U1) (he1 : A * (7359 / 10000 + 1) + E + Q * e1 * rr b0 ≤ Q * e1)
    (he0 : 0 ≤ e1) (hU0 : 0 ≤ U1) :
    UB U1 e1 := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [S]
  have hW0 : ∀ p ∈ W, 0 < p.1 := fun p hp => hW p hp
  have hR1' : ∀ r ∈ ((1, b0, Q) :: R : Runs), 1 ≤ r.1 ∧ r.1 ≤ r.2.1 := by
    intro r hr
    rcases List.mem_cons.1 hr with rfl | hr
    · exact ⟨le_rfl, by simp; omega⟩
    · exact hR1 r hr
  have hs := upper_struct W ((1, b0, Q) :: R) hW0 hR1' hpt N
  simp only [SR, Nat.div_one] at hs
  have hc := (CW_bounds W P hP0 hP hW h0 N hN).2
  have hsr := hSR N hN
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hK' := mul_le_mul_of_nonneg_right hK hN0
  have hlog := log_le_sqrt' N hN
  have hs1 := one_le_sqrt_nat N hN
  have hl0 : 0 ≤ Real.log N := Real.log_natCast_nonneg N
  have habs0 := absW_nonneg W
  have hA' : absW W * (Real.log N + 1) ≤ A * (7359 / 10000 + 1) * Real.sqrt N := by
    have h1 : Real.log N + 1 ≤ (7359 / 10000 + 1) * Real.sqrt N := by linarith
    have h2 : 0 ≤ Real.log N + 1 := by linarith
    calc absW W * (Real.log N + 1) ≤ A * (Real.log N + 1) := mul_le_mul_of_nonneg_right hA h2
      _ ≤ A * ((7359 / 10000 + 1) * Real.sqrt N) :=
          mul_le_mul_of_nonneg_left h1 (le_trans habs0 hA)
      _ = _ := by ring
  have hih := ih (N / b0) (Nat.div_lt_self hN (by omega))
  have f0 := floor_le N b0
  have q0 := sqrt_div_le N b0 (by omega)
  have hb0R : (0 : ℝ) < b0 := by exact_mod_cast (show 0 < b0 by omega)
  have hQ0 : (0 : ℝ) < Q := by exact_mod_cast hQ
  have t1 : U1 * ((N / b0 : ℕ) : ℝ) ≤ U1 * ((N : ℝ) / b0) := mul_le_mul_of_nonneg_left f0 hU0
  have t2 : e1 * Real.sqrt ((N / b0 : ℕ) : ℝ) ≤ e1 * (rr b0 * Real.sqrt N) :=
    mul_le_mul_of_nonneg_left q0 he0
  have hU1N : (K - G + Q * U1 / b0) * N ≤ Q * U1 * N := mul_le_mul_of_nonneg_right hU1 hN0
  have he1N : (A * (7359 / 10000 + 1) + E + Q * e1 * rr b0) * Real.sqrt N ≤ Q * e1 * Real.sqrt N :=
    mul_le_mul_of_nonneg_right he1 (Real.sqrt_nonneg _)
  have hdiv : (Q : ℝ) * U1 / b0 * N = Q * (U1 * ((N : ℝ) / b0)) := by
    field_simp
  have hmain : (Q : ℝ) * S N ≤ Q * (U1 * N + e1 * Real.sqrt N) := by
    push_cast at hs
    nlinarith
  exact le_of_mul_le_mul_left hmain hQ0

end E699N3
end

/-! ### from B3ChebLib.lean -/
section
/-! Erdős 699, band j ≤ 3i: infrastructure for weight systems on divisors of 13860 (Grok Bot). -/

namespace E699N3
open Real Finset

/-- Nat evaluation of a nonnegative weight list. -/
private def evN : List (ℕ × ℕ) → ℕ → ℕ
  | [], _ => 0
  | p :: W, k => p.2 * (k / p.1) + evN W k

private def posW (L : List (ℕ × ℕ)) : Weights := L.map (fun p => (p.1, (p.2 : ℤ)))
private def negW (L : List (ℕ × ℕ)) : Weights := L.map (fun p => (p.1, -(p.2 : ℤ)))

theorem fW_append (A B : Weights) (k : ℕ) : fW (A ++ B) k = fW A k + fW B k := by
  induction A with
  | nil => simp [fW]
  | cons p A ih => simp only [List.cons_append, fW, ih]; ring

theorem fW_posW (L : List (ℕ × ℕ)) (k : ℕ) : fW (posW L) k = (evN L k : ℤ) := by
  induction L with
  | nil => simp [posW, fW, evN]
  | cons p L ih => simp only [posW, List.map_cons, fW, evN] at ih ⊢; rw [ih]; push_cast; ring

theorem fW_negW (L : List (ℕ × ℕ)) (k : ℕ) : fW (negW L) k = -(evN L k : ℤ) := by
  induction L with
  | nil => simp [negW, fW, evN]
  | cons p L ih => simp only [negW, List.map_cons, fW, evN] at ih ⊢; rw [ih]; push_cast; ring

private def mkW (A B : List (ℕ × ℕ)) : Weights := posW A ++ negW B

theorem fW_mkW (A B : List (ℕ × ℕ)) (k : ℕ) : fW (mkW A B) k = (evN A k : ℤ) - evN B k := by
  rw [mkW, fW_append, fW_posW, fW_negW]; ring

theorem KW_append (A B : Weights) : KW (A ++ B) = KW A + KW B := by
  induction A with
  | nil => simp [KW]
  | cons p A ih => simp only [List.cons_append, KW, ih]; ring

theorem absW_append (A B : Weights) : absW (A ++ B) = absW A + absW B := by
  induction A with
  | nil => simp [absW]
  | cons p A ih => simp only [List.cons_append, absW, ih]; ring

/-- Sum of a Nat weight list. -/
private def sumN : List (ℕ × ℕ) → ℕ
  | [] => 0
  | p :: L => p.2 + sumN L

theorem absW_mkW (A B : List (ℕ × ℕ)) : absW (mkW A B) = (sumN A + sumN B : ℕ) := by
  rw [mkW, absW_append]
  have h1 : ∀ L : List (ℕ × ℕ), absW (posW L) = (sumN L : ℝ) := by
    intro L; induction L with
    | nil => simp [posW, absW, sumN]
    | cons p L ih => simp only [posW, List.map_cons, absW, sumN] at ih ⊢; rw [ih]; push_cast
                     rw [abs_of_nonneg (by positivity)]
  have h2 : ∀ L : List (ℕ × ℕ), absW (negW L) = (sumN L : ℝ) := by
    intro L; induction L with
    | nil => simp [negW, absW, sumN]
    | cons p L ih => simp only [negW, List.map_cons, absW, sumN] at ih ⊢; rw [ih]; push_cast
                     rw [abs_neg, abs_of_nonneg (by positivity)]
  rw [h1, h2]; push_cast; ring

/-! ### Chunked Nat loops for the kernel -/

private def loopAll (f : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, _ => true
  | n + 1, a => f a && loopAll f n (a + 1)

theorem loopAll_sound (f : ℕ → Bool) : ∀ (n a : ℕ), loopAll f n a = true → ∀ k, a ≤ k → k < a + n → f k = true
  | 0, a, _, k, h1, h2 => by omega
  | n + 1, a, h, k, h1, h2 => by
    simp only [loopAll, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
    · exact h.1
    · exact loopAll_sound f n (a + 1) h.2 k (by omega) (by omega)

/-! ### Exponent-form logarithms for 13860-smooth numbers -/

theorem log_smooth (a b c d e : ℕ) :
    Real.log ((2 : ℝ) ^ a * 3 ^ b * 5 ^ c * 7 ^ d * 11 ^ e) =
      a * Real.log 2 + b * Real.log 3 + c * Real.log 5 + d * Real.log 7 + e * Real.log 11 := by
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow]

/-! ### Bounds for log 11 via `log 11 = 2 log 2 + 2 log 5 - 2 log 3 + log (1 - 1/100)` -/

theorem log11_eq : Real.log 11 = 2 * Real.log 2 + 2 * Real.log 5 - 2 * Real.log 3 + Real.log (99 / 100) := by
  have h : (11 : ℝ) = 2 ^ 2 * 5 ^ 2 * (99 / 100) / 3 ^ 2 := by norm_num
  conv_lhs => rw [h]
  rw [Real.log_div (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
    Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow, Real.log_pow]
  push_cast; ring

theorem log099_bounds : -(12060403 / 1200000000 : ℝ) - 1 / 9900000000 ≤ Real.log (99 / 100) ∧
    Real.log (99 / 100) ≤ -(12060403 / 1200000000 : ℝ) + 1 / 9900000000 := by
  have h := Real.abs_log_sub_add_sum_range_le (x := 1 / 100) (by norm_num) 4
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h
  rw [abs_le] at h
  constructor <;> linarith [h.1, h.2]

end E699N3
end

/-! ### from B3RH.lean -/
section
/-! Erdős 699, band j ≤ 3i: bootstrap rounds on divisors of 13860 (generated). -/

namespace E699N3
open Real Finset

theorem lg_2 : Real.log (2 : ℝ) = 1 * Real.log 2 + 0 * Real.log 3 + 0 * Real.log 5 + 0 * Real.log 7 + 0 * Real.log 11 := by
  rw [show (2 : ℝ) = (2 : ℝ) ^ 1 * 3 ^ 0 * 5 ^ 0 * 7 ^ 0 * 11 ^ 0 by norm_num, log_smooth 1 0 0 0 0]
  push_cast; ring

theorem lg_3 : Real.log (3 : ℝ) = 0 * Real.log 2 + 1 * Real.log 3 + 0 * Real.log 5 + 0 * Real.log 7 + 0 * Real.log 11 := by
  rw [show (3 : ℝ) = (2 : ℝ) ^ 0 * 3 ^ 1 * 5 ^ 0 * 7 ^ 0 * 11 ^ 0 by norm_num, log_smooth 0 1 0 0 0]
  push_cast; ring

theorem lg_4 : Real.log (4 : ℝ) = 2 * Real.log 2 + 0 * Real.log 3 + 0 * Real.log 5 + 0 * Real.log 7 + 0 * Real.log 11 := by
  rw [show (4 : ℝ) = (2 : ℝ) ^ 2 * 3 ^ 0 * 5 ^ 0 * 7 ^ 0 * 11 ^ 0 by norm_num, log_smooth 2 0 0 0 0]
  push_cast; ring

theorem lg_5 : Real.log (5 : ℝ) = 0 * Real.log 2 + 0 * Real.log 3 + 1 * Real.log 5 + 0 * Real.log 7 + 0 * Real.log 11 := by
  rw [show (5 : ℝ) = (2 : ℝ) ^ 0 * 3 ^ 0 * 5 ^ 1 * 7 ^ 0 * 11 ^ 0 by norm_num, log_smooth 0 0 1 0 0]
  push_cast; ring

theorem lg_6 : Real.log (6 : ℝ) = 1 * Real.log 2 + 1 * Real.log 3 + 0 * Real.log 5 + 0 * Real.log 7 + 0 * Real.log 11 := by
  rw [show (6 : ℝ) = (2 : ℝ) ^ 1 * 3 ^ 1 * 5 ^ 0 * 7 ^ 0 * 11 ^ 0 by norm_num, log_smooth 1 1 0 0 0]
  push_cast; ring

theorem lg_7 : Real.log (7 : ℝ) = 0 * Real.log 2 + 0 * Real.log 3 + 0 * Real.log 5 + 1 * Real.log 7 + 0 * Real.log 11 := by
  rw [show (7 : ℝ) = (2 : ℝ) ^ 0 * 3 ^ 0 * 5 ^ 0 * 7 ^ 1 * 11 ^ 0 by norm_num, log_smooth 0 0 0 1 0]
  push_cast; ring

theorem lg_9 : Real.log (9 : ℝ) = 0 * Real.log 2 + 2 * Real.log 3 + 0 * Real.log 5 + 0 * Real.log 7 + 0 * Real.log 11 := by
  rw [show (9 : ℝ) = (2 : ℝ) ^ 0 * 3 ^ 2 * 5 ^ 0 * 7 ^ 0 * 11 ^ 0 by norm_num, log_smooth 0 2 0 0 0]
  push_cast; ring

theorem lg_10 : Real.log (10 : ℝ) = 1 * Real.log 2 + 0 * Real.log 3 + 1 * Real.log 5 + 0 * Real.log 7 + 0 * Real.log 11 := by
  rw [show (10 : ℝ) = (2 : ℝ) ^ 1 * 3 ^ 0 * 5 ^ 1 * 7 ^ 0 * 11 ^ 0 by norm_num, log_smooth 1 0 1 0 0]
  push_cast; ring

theorem lg_11 : Real.log (11 : ℝ) = 0 * Real.log 2 + 0 * Real.log 3 + 0 * Real.log 5 + 0 * Real.log 7 + 1 * Real.log 11 := by
  rw [show (11 : ℝ) = (2 : ℝ) ^ 0 * 3 ^ 0 * 5 ^ 0 * 7 ^ 0 * 11 ^ 1 by norm_num, log_smooth 0 0 0 0 1]
  push_cast; ring

theorem lg_12 : Real.log (12 : ℝ) = 2 * Real.log 2 + 1 * Real.log 3 + 0 * Real.log 5 + 0 * Real.log 7 + 0 * Real.log 11 := by
  rw [show (12 : ℝ) = (2 : ℝ) ^ 2 * 3 ^ 1 * 5 ^ 0 * 7 ^ 0 * 11 ^ 0 by norm_num, log_smooth 2 1 0 0 0]
  push_cast; ring

theorem lg_14 : Real.log (14 : ℝ) = 1 * Real.log 2 + 0 * Real.log 3 + 0 * Real.log 5 + 1 * Real.log 7 + 0 * Real.log 11 := by
  rw [show (14 : ℝ) = (2 : ℝ) ^ 1 * 3 ^ 0 * 5 ^ 0 * 7 ^ 1 * 11 ^ 0 by norm_num, log_smooth 1 0 0 1 0]
  push_cast; ring

theorem lg_15 : Real.log (15 : ℝ) = 0 * Real.log 2 + 1 * Real.log 3 + 1 * Real.log 5 + 0 * Real.log 7 + 0 * Real.log 11 := by
  rw [show (15 : ℝ) = (2 : ℝ) ^ 0 * 3 ^ 1 * 5 ^ 1 * 7 ^ 0 * 11 ^ 0 by norm_num, log_smooth 0 1 1 0 0]
  push_cast; ring

theorem lg_18 : Real.log (18 : ℝ) = 1 * Real.log 2 + 2 * Real.log 3 + 0 * Real.log 5 + 0 * Real.log 7 + 0 * Real.log 11 := by
  rw [show (18 : ℝ) = (2 : ℝ) ^ 1 * 3 ^ 2 * 5 ^ 0 * 7 ^ 0 * 11 ^ 0 by norm_num, log_smooth 1 2 0 0 0]
  push_cast; ring

theorem lg_20 : Real.log (20 : ℝ) = 2 * Real.log 2 + 0 * Real.log 3 + 1 * Real.log 5 + 0 * Real.log 7 + 0 * Real.log 11 := by
  rw [show (20 : ℝ) = (2 : ℝ) ^ 2 * 3 ^ 0 * 5 ^ 1 * 7 ^ 0 * 11 ^ 0 by norm_num, log_smooth 2 0 1 0 0]
  push_cast; ring

theorem lg_21 : Real.log (21 : ℝ) = 0 * Real.log 2 + 1 * Real.log 3 + 0 * Real.log 5 + 1 * Real.log 7 + 0 * Real.log 11 := by
  rw [show (21 : ℝ) = (2 : ℝ) ^ 0 * 3 ^ 1 * 5 ^ 0 * 7 ^ 1 * 11 ^ 0 by norm_num, log_smooth 0 1 0 1 0]
  push_cast; ring

theorem lg_22 : Real.log (22 : ℝ) = 1 * Real.log 2 + 0 * Real.log 3 + 0 * Real.log 5 + 0 * Real.log 7 + 1 * Real.log 11 := by
  rw [show (22 : ℝ) = (2 : ℝ) ^ 1 * 3 ^ 0 * 5 ^ 0 * 7 ^ 0 * 11 ^ 1 by norm_num, log_smooth 1 0 0 0 1]
  push_cast; ring

theorem lg_28 : Real.log (28 : ℝ) = 2 * Real.log 2 + 0 * Real.log 3 + 0 * Real.log 5 + 1 * Real.log 7 + 0 * Real.log 11 := by
  rw [show (28 : ℝ) = (2 : ℝ) ^ 2 * 3 ^ 0 * 5 ^ 0 * 7 ^ 1 * 11 ^ 0 by norm_num, log_smooth 2 0 0 1 0]
  push_cast; ring

theorem lg_30 : Real.log (30 : ℝ) = 1 * Real.log 2 + 1 * Real.log 3 + 1 * Real.log 5 + 0 * Real.log 7 + 0 * Real.log 11 := by
  rw [show (30 : ℝ) = (2 : ℝ) ^ 1 * 3 ^ 1 * 5 ^ 1 * 7 ^ 0 * 11 ^ 0 by norm_num, log_smooth 1 1 1 0 0]
  push_cast; ring

theorem lg_33 : Real.log (33 : ℝ) = 0 * Real.log 2 + 1 * Real.log 3 + 0 * Real.log 5 + 0 * Real.log 7 + 1 * Real.log 11 := by
  rw [show (33 : ℝ) = (2 : ℝ) ^ 0 * 3 ^ 1 * 5 ^ 0 * 7 ^ 0 * 11 ^ 1 by norm_num, log_smooth 0 1 0 0 1]
  push_cast; ring

theorem lg_35 : Real.log (35 : ℝ) = 0 * Real.log 2 + 0 * Real.log 3 + 1 * Real.log 5 + 1 * Real.log 7 + 0 * Real.log 11 := by
  rw [show (35 : ℝ) = (2 : ℝ) ^ 0 * 3 ^ 0 * 5 ^ 1 * 7 ^ 1 * 11 ^ 0 by norm_num, log_smooth 0 0 1 1 0]
  push_cast; ring

theorem lg_36 : Real.log (36 : ℝ) = 2 * Real.log 2 + 2 * Real.log 3 + 0 * Real.log 5 + 0 * Real.log 7 + 0 * Real.log 11 := by
  rw [show (36 : ℝ) = (2 : ℝ) ^ 2 * 3 ^ 2 * 5 ^ 0 * 7 ^ 0 * 11 ^ 0 by norm_num, log_smooth 2 2 0 0 0]
  push_cast; ring

theorem lg_42 : Real.log (42 : ℝ) = 1 * Real.log 2 + 1 * Real.log 3 + 0 * Real.log 5 + 1 * Real.log 7 + 0 * Real.log 11 := by
  rw [show (42 : ℝ) = (2 : ℝ) ^ 1 * 3 ^ 1 * 5 ^ 0 * 7 ^ 1 * 11 ^ 0 by norm_num, log_smooth 1 1 0 1 0]
  push_cast; ring

theorem lg_44 : Real.log (44 : ℝ) = 2 * Real.log 2 + 0 * Real.log 3 + 0 * Real.log 5 + 0 * Real.log 7 + 1 * Real.log 11 := by
  rw [show (44 : ℝ) = (2 : ℝ) ^ 2 * 3 ^ 0 * 5 ^ 0 * 7 ^ 0 * 11 ^ 1 by norm_num, log_smooth 2 0 0 0 1]
  push_cast; ring

theorem lg_45 : Real.log (45 : ℝ) = 0 * Real.log 2 + 2 * Real.log 3 + 1 * Real.log 5 + 0 * Real.log 7 + 0 * Real.log 11 := by
  rw [show (45 : ℝ) = (2 : ℝ) ^ 0 * 3 ^ 2 * 5 ^ 1 * 7 ^ 0 * 11 ^ 0 by norm_num, log_smooth 0 2 1 0 0]
  push_cast; ring

theorem lg_55 : Real.log (55 : ℝ) = 0 * Real.log 2 + 0 * Real.log 3 + 1 * Real.log 5 + 0 * Real.log 7 + 1 * Real.log 11 := by
  rw [show (55 : ℝ) = (2 : ℝ) ^ 0 * 3 ^ 0 * 5 ^ 1 * 7 ^ 0 * 11 ^ 1 by norm_num, log_smooth 0 0 1 0 1]
  push_cast; ring

theorem lg_60 : Real.log (60 : ℝ) = 2 * Real.log 2 + 1 * Real.log 3 + 1 * Real.log 5 + 0 * Real.log 7 + 0 * Real.log 11 := by
  rw [show (60 : ℝ) = (2 : ℝ) ^ 2 * 3 ^ 1 * 5 ^ 1 * 7 ^ 0 * 11 ^ 0 by norm_num, log_smooth 2 1 1 0 0]
  push_cast; ring

theorem lg_63 : Real.log (63 : ℝ) = 0 * Real.log 2 + 2 * Real.log 3 + 0 * Real.log 5 + 1 * Real.log 7 + 0 * Real.log 11 := by
  rw [show (63 : ℝ) = (2 : ℝ) ^ 0 * 3 ^ 2 * 5 ^ 0 * 7 ^ 1 * 11 ^ 0 by norm_num, log_smooth 0 2 0 1 0]
  push_cast; ring

theorem lg_66 : Real.log (66 : ℝ) = 1 * Real.log 2 + 1 * Real.log 3 + 0 * Real.log 5 + 0 * Real.log 7 + 1 * Real.log 11 := by
  rw [show (66 : ℝ) = (2 : ℝ) ^ 1 * 3 ^ 1 * 5 ^ 0 * 7 ^ 0 * 11 ^ 1 by norm_num, log_smooth 1 1 0 0 1]
  push_cast; ring

theorem lg_70 : Real.log (70 : ℝ) = 1 * Real.log 2 + 0 * Real.log 3 + 1 * Real.log 5 + 1 * Real.log 7 + 0 * Real.log 11 := by
  rw [show (70 : ℝ) = (2 : ℝ) ^ 1 * 3 ^ 0 * 5 ^ 1 * 7 ^ 1 * 11 ^ 0 by norm_num, log_smooth 1 0 1 1 0]
  push_cast; ring

theorem lg_77 : Real.log (77 : ℝ) = 0 * Real.log 2 + 0 * Real.log 3 + 0 * Real.log 5 + 1 * Real.log 7 + 1 * Real.log 11 := by
  rw [show (77 : ℝ) = (2 : ℝ) ^ 0 * 3 ^ 0 * 5 ^ 0 * 7 ^ 1 * 11 ^ 1 by norm_num, log_smooth 0 0 0 1 1]
  push_cast; ring

theorem lg_84 : Real.log (84 : ℝ) = 2 * Real.log 2 + 1 * Real.log 3 + 0 * Real.log 5 + 1 * Real.log 7 + 0 * Real.log 11 := by
  rw [show (84 : ℝ) = (2 : ℝ) ^ 2 * 3 ^ 1 * 5 ^ 0 * 7 ^ 1 * 11 ^ 0 by norm_num, log_smooth 2 1 0 1 0]
  push_cast; ring

theorem lg_90 : Real.log (90 : ℝ) = 1 * Real.log 2 + 2 * Real.log 3 + 1 * Real.log 5 + 0 * Real.log 7 + 0 * Real.log 11 := by
  rw [show (90 : ℝ) = (2 : ℝ) ^ 1 * 3 ^ 2 * 5 ^ 1 * 7 ^ 0 * 11 ^ 0 by norm_num, log_smooth 1 2 1 0 0]
  push_cast; ring

theorem lg_99 : Real.log (99 : ℝ) = 0 * Real.log 2 + 2 * Real.log 3 + 0 * Real.log 5 + 0 * Real.log 7 + 1 * Real.log 11 := by
  rw [show (99 : ℝ) = (2 : ℝ) ^ 0 * 3 ^ 2 * 5 ^ 0 * 7 ^ 0 * 11 ^ 1 by norm_num, log_smooth 0 2 0 0 1]
  push_cast; ring

theorem lg_105 : Real.log (105 : ℝ) = 0 * Real.log 2 + 1 * Real.log 3 + 1 * Real.log 5 + 1 * Real.log 7 + 0 * Real.log 11 := by
  rw [show (105 : ℝ) = (2 : ℝ) ^ 0 * 3 ^ 1 * 5 ^ 1 * 7 ^ 1 * 11 ^ 0 by norm_num, log_smooth 0 1 1 1 0]
  push_cast; ring

theorem lg_110 : Real.log (110 : ℝ) = 1 * Real.log 2 + 0 * Real.log 3 + 1 * Real.log 5 + 0 * Real.log 7 + 1 * Real.log 11 := by
  rw [show (110 : ℝ) = (2 : ℝ) ^ 1 * 3 ^ 0 * 5 ^ 1 * 7 ^ 0 * 11 ^ 1 by norm_num, log_smooth 1 0 1 0 1]
  push_cast; ring

theorem lg_126 : Real.log (126 : ℝ) = 1 * Real.log 2 + 2 * Real.log 3 + 0 * Real.log 5 + 1 * Real.log 7 + 0 * Real.log 11 := by
  rw [show (126 : ℝ) = (2 : ℝ) ^ 1 * 3 ^ 2 * 5 ^ 0 * 7 ^ 1 * 11 ^ 0 by norm_num, log_smooth 1 2 0 1 0]
  push_cast; ring

theorem lg_132 : Real.log (132 : ℝ) = 2 * Real.log 2 + 1 * Real.log 3 + 0 * Real.log 5 + 0 * Real.log 7 + 1 * Real.log 11 := by
  rw [show (132 : ℝ) = (2 : ℝ) ^ 2 * 3 ^ 1 * 5 ^ 0 * 7 ^ 0 * 11 ^ 1 by norm_num, log_smooth 2 1 0 0 1]
  push_cast; ring

theorem lg_140 : Real.log (140 : ℝ) = 2 * Real.log 2 + 0 * Real.log 3 + 1 * Real.log 5 + 1 * Real.log 7 + 0 * Real.log 11 := by
  rw [show (140 : ℝ) = (2 : ℝ) ^ 2 * 3 ^ 0 * 5 ^ 1 * 7 ^ 1 * 11 ^ 0 by norm_num, log_smooth 2 0 1 1 0]
  push_cast; ring

theorem lg_154 : Real.log (154 : ℝ) = 1 * Real.log 2 + 0 * Real.log 3 + 0 * Real.log 5 + 1 * Real.log 7 + 1 * Real.log 11 := by
  rw [show (154 : ℝ) = (2 : ℝ) ^ 1 * 3 ^ 0 * 5 ^ 0 * 7 ^ 1 * 11 ^ 1 by norm_num, log_smooth 1 0 0 1 1]
  push_cast; ring

theorem lg_165 : Real.log (165 : ℝ) = 0 * Real.log 2 + 1 * Real.log 3 + 1 * Real.log 5 + 0 * Real.log 7 + 1 * Real.log 11 := by
  rw [show (165 : ℝ) = (2 : ℝ) ^ 0 * 3 ^ 1 * 5 ^ 1 * 7 ^ 0 * 11 ^ 1 by norm_num, log_smooth 0 1 1 0 1]
  push_cast; ring

theorem lg_180 : Real.log (180 : ℝ) = 2 * Real.log 2 + 2 * Real.log 3 + 1 * Real.log 5 + 0 * Real.log 7 + 0 * Real.log 11 := by
  rw [show (180 : ℝ) = (2 : ℝ) ^ 2 * 3 ^ 2 * 5 ^ 1 * 7 ^ 0 * 11 ^ 0 by norm_num, log_smooth 2 2 1 0 0]
  push_cast; ring

theorem lg_198 : Real.log (198 : ℝ) = 1 * Real.log 2 + 2 * Real.log 3 + 0 * Real.log 5 + 0 * Real.log 7 + 1 * Real.log 11 := by
  rw [show (198 : ℝ) = (2 : ℝ) ^ 1 * 3 ^ 2 * 5 ^ 0 * 7 ^ 0 * 11 ^ 1 by norm_num, log_smooth 1 2 0 0 1]
  push_cast; ring

theorem lg_210 : Real.log (210 : ℝ) = 1 * Real.log 2 + 1 * Real.log 3 + 1 * Real.log 5 + 1 * Real.log 7 + 0 * Real.log 11 := by
  rw [show (210 : ℝ) = (2 : ℝ) ^ 1 * 3 ^ 1 * 5 ^ 1 * 7 ^ 1 * 11 ^ 0 by norm_num, log_smooth 1 1 1 1 0]
  push_cast; ring

theorem lg_220 : Real.log (220 : ℝ) = 2 * Real.log 2 + 0 * Real.log 3 + 1 * Real.log 5 + 0 * Real.log 7 + 1 * Real.log 11 := by
  rw [show (220 : ℝ) = (2 : ℝ) ^ 2 * 3 ^ 0 * 5 ^ 1 * 7 ^ 0 * 11 ^ 1 by norm_num, log_smooth 2 0 1 0 1]
  push_cast; ring

theorem lg_231 : Real.log (231 : ℝ) = 0 * Real.log 2 + 1 * Real.log 3 + 0 * Real.log 5 + 1 * Real.log 7 + 1 * Real.log 11 := by
  rw [show (231 : ℝ) = (2 : ℝ) ^ 0 * 3 ^ 1 * 5 ^ 0 * 7 ^ 1 * 11 ^ 1 by norm_num, log_smooth 0 1 0 1 1]
  push_cast; ring

theorem lg_252 : Real.log (252 : ℝ) = 2 * Real.log 2 + 2 * Real.log 3 + 0 * Real.log 5 + 1 * Real.log 7 + 0 * Real.log 11 := by
  rw [show (252 : ℝ) = (2 : ℝ) ^ 2 * 3 ^ 2 * 5 ^ 0 * 7 ^ 1 * 11 ^ 0 by norm_num, log_smooth 2 2 0 1 0]
  push_cast; ring

theorem lg_308 : Real.log (308 : ℝ) = 2 * Real.log 2 + 0 * Real.log 3 + 0 * Real.log 5 + 1 * Real.log 7 + 1 * Real.log 11 := by
  rw [show (308 : ℝ) = (2 : ℝ) ^ 2 * 3 ^ 0 * 5 ^ 0 * 7 ^ 1 * 11 ^ 1 by norm_num, log_smooth 2 0 0 1 1]
  push_cast; ring

theorem lg_315 : Real.log (315 : ℝ) = 0 * Real.log 2 + 2 * Real.log 3 + 1 * Real.log 5 + 1 * Real.log 7 + 0 * Real.log 11 := by
  rw [show (315 : ℝ) = (2 : ℝ) ^ 0 * 3 ^ 2 * 5 ^ 1 * 7 ^ 1 * 11 ^ 0 by norm_num, log_smooth 0 2 1 1 0]
  push_cast; ring

theorem lg_330 : Real.log (330 : ℝ) = 1 * Real.log 2 + 1 * Real.log 3 + 1 * Real.log 5 + 0 * Real.log 7 + 1 * Real.log 11 := by
  rw [show (330 : ℝ) = (2 : ℝ) ^ 1 * 3 ^ 1 * 5 ^ 1 * 7 ^ 0 * 11 ^ 1 by norm_num, log_smooth 1 1 1 0 1]
  push_cast; ring

theorem lg_385 : Real.log (385 : ℝ) = 0 * Real.log 2 + 0 * Real.log 3 + 1 * Real.log 5 + 1 * Real.log 7 + 1 * Real.log 11 := by
  rw [show (385 : ℝ) = (2 : ℝ) ^ 0 * 3 ^ 0 * 5 ^ 1 * 7 ^ 1 * 11 ^ 1 by norm_num, log_smooth 0 0 1 1 1]
  push_cast; ring

theorem lg_396 : Real.log (396 : ℝ) = 2 * Real.log 2 + 2 * Real.log 3 + 0 * Real.log 5 + 0 * Real.log 7 + 1 * Real.log 11 := by
  rw [show (396 : ℝ) = (2 : ℝ) ^ 2 * 3 ^ 2 * 5 ^ 0 * 7 ^ 0 * 11 ^ 1 by norm_num, log_smooth 2 2 0 0 1]
  push_cast; ring

theorem lg_420 : Real.log (420 : ℝ) = 2 * Real.log 2 + 1 * Real.log 3 + 1 * Real.log 5 + 1 * Real.log 7 + 0 * Real.log 11 := by
  rw [show (420 : ℝ) = (2 : ℝ) ^ 2 * 3 ^ 1 * 5 ^ 1 * 7 ^ 1 * 11 ^ 0 by norm_num, log_smooth 2 1 1 1 0]
  push_cast; ring

theorem lg_462 : Real.log (462 : ℝ) = 1 * Real.log 2 + 1 * Real.log 3 + 0 * Real.log 5 + 1 * Real.log 7 + 1 * Real.log 11 := by
  rw [show (462 : ℝ) = (2 : ℝ) ^ 1 * 3 ^ 1 * 5 ^ 0 * 7 ^ 1 * 11 ^ 1 by norm_num, log_smooth 1 1 0 1 1]
  push_cast; ring

theorem lg_495 : Real.log (495 : ℝ) = 0 * Real.log 2 + 2 * Real.log 3 + 1 * Real.log 5 + 0 * Real.log 7 + 1 * Real.log 11 := by
  rw [show (495 : ℝ) = (2 : ℝ) ^ 0 * 3 ^ 2 * 5 ^ 1 * 7 ^ 0 * 11 ^ 1 by norm_num, log_smooth 0 2 1 0 1]
  push_cast; ring

theorem lg_630 : Real.log (630 : ℝ) = 1 * Real.log 2 + 2 * Real.log 3 + 1 * Real.log 5 + 1 * Real.log 7 + 0 * Real.log 11 := by
  rw [show (630 : ℝ) = (2 : ℝ) ^ 1 * 3 ^ 2 * 5 ^ 1 * 7 ^ 1 * 11 ^ 0 by norm_num, log_smooth 1 2 1 1 0]
  push_cast; ring

theorem lg_660 : Real.log (660 : ℝ) = 2 * Real.log 2 + 1 * Real.log 3 + 1 * Real.log 5 + 0 * Real.log 7 + 1 * Real.log 11 := by
  rw [show (660 : ℝ) = (2 : ℝ) ^ 2 * 3 ^ 1 * 5 ^ 1 * 7 ^ 0 * 11 ^ 1 by norm_num, log_smooth 2 1 1 0 1]
  push_cast; ring

theorem lg_693 : Real.log (693 : ℝ) = 0 * Real.log 2 + 2 * Real.log 3 + 0 * Real.log 5 + 1 * Real.log 7 + 1 * Real.log 11 := by
  rw [show (693 : ℝ) = (2 : ℝ) ^ 0 * 3 ^ 2 * 5 ^ 0 * 7 ^ 1 * 11 ^ 1 by norm_num, log_smooth 0 2 0 1 1]
  push_cast; ring

theorem lg_770 : Real.log (770 : ℝ) = 1 * Real.log 2 + 0 * Real.log 3 + 1 * Real.log 5 + 1 * Real.log 7 + 1 * Real.log 11 := by
  rw [show (770 : ℝ) = (2 : ℝ) ^ 1 * 3 ^ 0 * 5 ^ 1 * 7 ^ 1 * 11 ^ 1 by norm_num, log_smooth 1 0 1 1 1]
  push_cast; ring

theorem lg_924 : Real.log (924 : ℝ) = 2 * Real.log 2 + 1 * Real.log 3 + 0 * Real.log 5 + 1 * Real.log 7 + 1 * Real.log 11 := by
  rw [show (924 : ℝ) = (2 : ℝ) ^ 2 * 3 ^ 1 * 5 ^ 0 * 7 ^ 1 * 11 ^ 1 by norm_num, log_smooth 2 1 0 1 1]
  push_cast; ring

theorem lg_990 : Real.log (990 : ℝ) = 1 * Real.log 2 + 2 * Real.log 3 + 1 * Real.log 5 + 0 * Real.log 7 + 1 * Real.log 11 := by
  rw [show (990 : ℝ) = (2 : ℝ) ^ 1 * 3 ^ 2 * 5 ^ 1 * 7 ^ 0 * 11 ^ 1 by norm_num, log_smooth 1 2 1 0 1]
  push_cast; ring

theorem lg_1155 : Real.log (1155 : ℝ) = 0 * Real.log 2 + 1 * Real.log 3 + 1 * Real.log 5 + 1 * Real.log 7 + 1 * Real.log 11 := by
  rw [show (1155 : ℝ) = (2 : ℝ) ^ 0 * 3 ^ 1 * 5 ^ 1 * 7 ^ 1 * 11 ^ 1 by norm_num, log_smooth 0 1 1 1 1]
  push_cast; ring

theorem lg_1260 : Real.log (1260 : ℝ) = 2 * Real.log 2 + 2 * Real.log 3 + 1 * Real.log 5 + 1 * Real.log 7 + 0 * Real.log 11 := by
  rw [show (1260 : ℝ) = (2 : ℝ) ^ 2 * 3 ^ 2 * 5 ^ 1 * 7 ^ 1 * 11 ^ 0 by norm_num, log_smooth 2 2 1 1 0]
  push_cast; ring

theorem lg_1386 : Real.log (1386 : ℝ) = 1 * Real.log 2 + 2 * Real.log 3 + 0 * Real.log 5 + 1 * Real.log 7 + 1 * Real.log 11 := by
  rw [show (1386 : ℝ) = (2 : ℝ) ^ 1 * 3 ^ 2 * 5 ^ 0 * 7 ^ 1 * 11 ^ 1 by norm_num, log_smooth 1 2 0 1 1]
  push_cast; ring

theorem lg_1540 : Real.log (1540 : ℝ) = 2 * Real.log 2 + 0 * Real.log 3 + 1 * Real.log 5 + 1 * Real.log 7 + 1 * Real.log 11 := by
  rw [show (1540 : ℝ) = (2 : ℝ) ^ 2 * 3 ^ 0 * 5 ^ 1 * 7 ^ 1 * 11 ^ 1 by norm_num, log_smooth 2 0 1 1 1]
  push_cast; ring

theorem lg_1980 : Real.log (1980 : ℝ) = 2 * Real.log 2 + 2 * Real.log 3 + 1 * Real.log 5 + 0 * Real.log 7 + 1 * Real.log 11 := by
  rw [show (1980 : ℝ) = (2 : ℝ) ^ 2 * 3 ^ 2 * 5 ^ 1 * 7 ^ 0 * 11 ^ 1 by norm_num, log_smooth 2 2 1 0 1]
  push_cast; ring

theorem lg_2310 : Real.log (2310 : ℝ) = 1 * Real.log 2 + 1 * Real.log 3 + 1 * Real.log 5 + 1 * Real.log 7 + 1 * Real.log 11 := by
  rw [show (2310 : ℝ) = (2 : ℝ) ^ 1 * 3 ^ 1 * 5 ^ 1 * 7 ^ 1 * 11 ^ 1 by norm_num, log_smooth 1 1 1 1 1]
  push_cast; ring

theorem lg_2772 : Real.log (2772 : ℝ) = 2 * Real.log 2 + 2 * Real.log 3 + 0 * Real.log 5 + 1 * Real.log 7 + 1 * Real.log 11 := by
  rw [show (2772 : ℝ) = (2 : ℝ) ^ 2 * 3 ^ 2 * 5 ^ 0 * 7 ^ 1 * 11 ^ 1 by norm_num, log_smooth 2 2 0 1 1]
  push_cast; ring

theorem lg_3465 : Real.log (3465 : ℝ) = 0 * Real.log 2 + 2 * Real.log 3 + 1 * Real.log 5 + 1 * Real.log 7 + 1 * Real.log 11 := by
  rw [show (3465 : ℝ) = (2 : ℝ) ^ 0 * 3 ^ 2 * 5 ^ 1 * 7 ^ 1 * 11 ^ 1 by norm_num, log_smooth 0 2 1 1 1]
  push_cast; ring

theorem lg_4620 : Real.log (4620 : ℝ) = 2 * Real.log 2 + 1 * Real.log 3 + 1 * Real.log 5 + 1 * Real.log 7 + 1 * Real.log 11 := by
  rw [show (4620 : ℝ) = (2 : ℝ) ^ 2 * 3 ^ 1 * 5 ^ 1 * 7 ^ 1 * 11 ^ 1 by norm_num, log_smooth 2 1 1 1 1]
  push_cast; ring

theorem lg_6930 : Real.log (6930 : ℝ) = 1 * Real.log 2 + 2 * Real.log 3 + 1 * Real.log 5 + 1 * Real.log 7 + 1 * Real.log 11 := by
  rw [show (6930 : ℝ) = (2 : ℝ) ^ 1 * 3 ^ 2 * 5 ^ 1 * 7 ^ 1 * 11 ^ 1 by norm_num, log_smooth 1 2 1 1 1]
  push_cast; ring

theorem lg_13860 : Real.log (13860 : ℝ) = 2 * Real.log 2 + 2 * Real.log 3 + 1 * Real.log 5 + 1 * Real.log 7 + 1 * Real.log 11 := by
  rw [show (13860 : ℝ) = (2 : ℝ) ^ 2 * 3 ^ 2 * 5 ^ 1 * 7 ^ 1 * 11 ^ 1 by norm_num, log_smooth 2 2 1 1 1]
  push_cast; ring

theorem log11_lo : (((2373915917999 : ℝ) / 990000000000) : ℝ) ≤ Real.log 11 := by
  rw [log11_eq]; linarith [log099_bounds.1, log2_lo', log5_lo, log3_hi]
theorem log11_hi : Real.log 11 ≤ (((2373916719109 : ℝ) / 990000000000) : ℝ) := by
  rw [log11_eq]; linarith [log099_bounds.2, log2_hi', log5_hi, log3_lo]


end E699N3
end

/-! ### from B3S_L0.lean -/
section
namespace E699N3
open Real Finset

theorem rt_1 : rt 1 = 1000 := by decide +kernel
theorem rt_10 : rt 10 = 3162 := by decide +kernel
theorem rt_13 : rt 13 = 3605 := by decide +kernel
theorem rt_14 : rt 14 = 3741 := by decide +kernel
theorem rt_15 : rt 15 = 3872 := by decide +kernel
theorem rt_17 : rt 17 = 4123 := by decide +kernel
theorem rt_19 : rt 19 = 4358 := by decide +kernel
theorem rt_20 : rt 20 = 4472 := by decide +kernel
theorem rt_21 : rt 21 = 4582 := by decide +kernel
theorem rt_23 : rt 23 = 4795 := by decide +kernel
theorem rt_24 : rt 24 = 4898 := by decide +kernel
theorem rt_28 : rt 28 = 5291 := by decide +kernel
theorem rt_29 : rt 29 = 5385 := by decide +kernel
theorem rt_31 : rt 31 = 5567 := by decide +kernel
theorem rt_35 : rt 35 = 5916 := by decide +kernel
theorem rt_36 : rt 36 = 6000 := by decide +kernel
theorem rt_40 : rt 40 = 6324 := by decide +kernel

private def L0_p : List (ℕ × ℕ) := [(1, 6), (6, 6), (10, 6), (14, 6), (21, 8), (33, 6), (35, 2), (36, 6), (44, 4), (45, 2), (55, 6), (60, 8), (77, 2), (84, 8), (90, 5), (126, 12), (140, 2), (154, 7), (198, 7), (210, 15), (220, 2), (315, 4), (330, 15), (462, 5), (495, 6), (693, 18), (770, 12), (924, 4), (1155, 12), (1260, 17), (1980, 19), (2772, 11), (4620, 17), (6930, 32), (13860, 9)]
private def L0_n : List (ℕ × ℕ) := [(2, 6), (3, 6), (5, 6), (7, 6), (11, 6), (12, 6), (18, 6), (20, 2), (30, 6), (42, 14), (63, 6), (66, 2), (70, 8), (99, 5), (105, 4), (110, 6), (132, 4), (165, 11), (180, 9), (231, 9), (252, 13), (385, 8), (420, 11), (630, 12), (660, 4), (990, 17), (1386, 21), (1540, 6), (2310, 26), (3465, 16)]
private def WL0 : Weights := mkW L0_p L0_n
private def RL0 : Runs := []

theorem WL0_pos : ∀ p ∈ WL0, 1 ≤ p.1 := by decide +kernel
theorem WL0_pos0 : ∀ p ∈ WL0, 0 < p.1 := by decide +kernel
theorem WL0_dvd : ∀ p ∈ WL0, p.1 ∣ 13860 := by decide +kernel
theorem WL0_mean : fW WL0 13860 = 0 := by rw [WL0, fW_mkW]; decide +kernel
theorem RL0_ok : ∀ r ∈ RL0, 1 ≤ r.1 ∧ r.1 ≤ r.2.1 := by decide +kernel
theorem RL0_B : ∀ r ∈ RL0, r.2.1 ≤ 1 := by decide +kernel

theorem L0_c0 : loopAll (fun k => Nat.ble (evN L0_p k) (6 + evN L0_n k)) 1980 0 = true := by decide +kernel
theorem L0_c1 : loopAll (fun k => Nat.ble (evN L0_p k) (6 + evN L0_n k)) 1980 1980 = true := by decide +kernel
theorem L0_c2 : loopAll (fun k => Nat.ble (evN L0_p k) (6 + evN L0_n k)) 1980 3960 = true := by decide +kernel
theorem L0_c3 : loopAll (fun k => Nat.ble (evN L0_p k) (6 + evN L0_n k)) 1980 5940 = true := by decide +kernel
theorem L0_c4 : loopAll (fun k => Nat.ble (evN L0_p k) (6 + evN L0_n k)) 1980 7920 = true := by decide +kernel
theorem L0_c5 : loopAll (fun k => Nat.ble (evN L0_p k) (6 + evN L0_n k)) 1980 9900 = true := by decide +kernel
theorem L0_c6 : loopAll (fun k => Nat.ble (evN L0_p k) (6 + evN L0_n k)) 1980 11880 = true := by decide +kernel
theorem L0_per : ∀ k < 13860, fW WL0 k ≤ 6 := by
  intro k hk
  have key : Nat.ble (evN L0_p k) (6 + evN L0_n k) = true := by
    by_cases h0 : k < 1980
    · exact loopAll_sound _ 1980 0 L0_c0 k (by omega) (by omega)
    by_cases h1 : k < 3960
    · exact loopAll_sound _ 1980 1980 L0_c1 k (by omega) (by omega)
    by_cases h2 : k < 5940
    · exact loopAll_sound _ 1980 3960 L0_c2 k (by omega) (by omega)
    by_cases h3 : k < 7920
    · exact loopAll_sound _ 1980 5940 L0_c3 k (by omega) (by omega)
    by_cases h4 : k < 9900
    · exact loopAll_sound _ 1980 7920 L0_c4 k (by omega) (by omega)
    by_cases h5 : k < 11880
    · exact loopAll_sound _ 1980 9900 L0_c5 k (by omega) (by omega)
    exact loopAll_sound _ 1980 11880 L0_c6 k (by omega) (by omega)
  rw [Nat.ble_eq] at key
  rw [WL0, fW_mkW]
  omega

theorem L0_small : ∀ k < 1, 1 ≤ k → fW WL0 k + hR RL0 k ≤ 6 := by decide +kernel
theorem L0_pt : ∀ k, 1 ≤ k → fW WL0 k + hR RL0 k ≤ 6 :=
  lower_pt WL0 RL0 6 13860 1 (by norm_num) WL0_dvd WL0_mean RL0_B L0_small L0_per

set_option maxRecDepth 20000 in
theorem L0_KW : ((220883195110747 : ℝ) / 38981250000000) ≤ KW WL0 := by
  simp only [WL0, L0_p, L0_n, mkW, posW, negW, List.map_cons, List.map_nil, List.cons_append, List.nil_append, KW]
  push_cast
  simp only [Real.log_one, lg_4, lg_6, lg_9, lg_10, lg_12, lg_14, lg_15, lg_18, lg_20, lg_21, lg_22, lg_28, lg_30, lg_33, lg_35, lg_36, lg_42, lg_44, lg_45, lg_55, lg_60, lg_63, lg_66, lg_70, lg_77, lg_84, lg_90, lg_99, lg_105, lg_110, lg_126, lg_132, lg_140, lg_154, lg_165, lg_180, lg_198, lg_210, lg_220, lg_231, lg_252, lg_308, lg_315, lg_330, lg_385, lg_396, lg_420, lg_462, lg_495, lg_630, lg_660, lg_693, lg_770, lg_924, lg_990, lg_1155, lg_1260, lg_1386, lg_1540, lg_1980, lg_2310, lg_2772, lg_3465, lg_4620, lg_6930, lg_13860]
  linarith [log2_lo', log2_hi', log3_lo, log3_hi, log5_lo, log5_hi, log7_lo, log7_hi, log11_lo, log11_hi]

theorem L0_abs : absW WL0 ≤ 569 := by
  rw [WL0, absW_mkW]; norm_num [sumN, L0_p, L0_n]

theorem LB_L0 : LB ((944399 : ℝ) / 1000000) ((165 : ℝ) / 1) :=
  lower_round WL0 RL0 6 13860 (by norm_num) (by norm_num) WL0_pos WL0_dvd WL0_mean RL0_ok L0_pt
    (G := 0) (E := 0) L0_KW L0_abs (fun N _ => by simp [SR, RL0])
    (by norm_num)
    (by norm_num)


end E699N3
end

/-! ### from B3S_U0.lean -/
section
namespace E699N3
open Real Finset

private def U0_p : List (ℕ × ℕ) := [(1, 2), (6, 2), (10, 2), (15, 2), (22, 2), (33, 1), (35, 1), (36, 2), (55, 2), (60, 2), (90, 4), (99, 3), (126, 4), (140, 2), (154, 4), (210, 6), (220, 2), (231, 3), (330, 7), (396, 3), (495, 5), (693, 1), (770, 3), (924, 1), (1155, 2), (1260, 3), (1980, 2)]
private def U0_n : List (ℕ × ℕ) := [(2, 2), (3, 2), (5, 2), (7, 2), (11, 2), (18, 2), (20, 2), (30, 4), (45, 2), (66, 1), (70, 1), (77, 2), (105, 3), (110, 4), (132, 2), (165, 3), (180, 3), (198, 4), (252, 5), (308, 4), (385, 3), (420, 2), (462, 3), (630, 6), (660, 2), (990, 6), (1386, 1), (1540, 2), (2310, 1), (2772, 2), (3465, 3), (4620, 4), (13860, 7)]
private def WU0 : Weights := mkW U0_p U0_n
private def RU0 : Runs := []

theorem WU0_pos : ∀ p ∈ WU0, 1 ≤ p.1 := by decide +kernel
theorem WU0_pos0 : ∀ p ∈ WU0, 0 < p.1 := by decide +kernel
theorem WU0_dvd : ∀ p ∈ WU0, p.1 ∣ 13860 := by decide +kernel
theorem WU0_mean : fW WU0 13860 = 0 := by rw [WU0, fW_mkW]; decide +kernel
theorem RU0_ok : ∀ r ∈ RU0, 1 ≤ r.1 ∧ r.1 ≤ r.2.1 := by decide +kernel
theorem RU0_B : ∀ r ∈ RU0, r.2.1 ≤ 21 := by decide +kernel

theorem U0_c0 : loopAll (fun k => Nat.ble (evN U0_n k) (evN U0_p k)) 1980 0 = true := by decide +kernel
theorem U0_c1 : loopAll (fun k => Nat.ble (evN U0_n k) (evN U0_p k)) 1980 1980 = true := by decide +kernel
theorem U0_c2 : loopAll (fun k => Nat.ble (evN U0_n k) (evN U0_p k)) 1980 3960 = true := by decide +kernel
theorem U0_c3 : loopAll (fun k => Nat.ble (evN U0_n k) (evN U0_p k)) 1980 5940 = true := by decide +kernel
theorem U0_c4 : loopAll (fun k => Nat.ble (evN U0_n k) (evN U0_p k)) 1980 7920 = true := by decide +kernel
theorem U0_c5 : loopAll (fun k => Nat.ble (evN U0_n k) (evN U0_p k)) 1980 9900 = true := by decide +kernel
theorem U0_c6 : loopAll (fun k => Nat.ble (evN U0_n k) (evN U0_p k)) 1980 11880 = true := by decide +kernel
theorem U0_per : ∀ k < 13860, 0 ≤ fW WU0 k := by
  intro k hk
  have key : Nat.ble (evN U0_n k) (evN U0_p k) = true := by
    by_cases h0 : k < 1980
    · exact loopAll_sound _ 1980 0 U0_c0 k (by omega) (by omega)
    by_cases h1 : k < 3960
    · exact loopAll_sound _ 1980 1980 U0_c1 k (by omega) (by omega)
    by_cases h2 : k < 5940
    · exact loopAll_sound _ 1980 3960 U0_c2 k (by omega) (by omega)
    by_cases h3 : k < 7920
    · exact loopAll_sound _ 1980 5940 U0_c3 k (by omega) (by omega)
    by_cases h4 : k < 9900
    · exact loopAll_sound _ 1980 7920 U0_c4 k (by omega) (by omega)
    by_cases h5 : k < 11880
    · exact loopAll_sound _ 1980 9900 U0_c5 k (by omega) (by omega)
    exact loopAll_sound _ 1980 11880 U0_c6 k (by omega) (by omega)
  rw [Nat.ble_eq] at key
  rw [WU0, fW_mkW]
  omega

theorem U0_small : ∀ k < 21, 1 ≤ k → hR ((1, 21, 2) :: RU0) k ≤ fW WU0 k := by decide +kernel
theorem U0_B' : ∀ r ∈ ((1, 21, 2) :: RU0 : Runs), r.2.1 ≤ 21 := by decide +kernel
theorem U0_pt : ∀ k, 1 ≤ k → hR ((1, 21, 2) :: RU0) k ≤ fW WU0 k :=
  upper_pt WU0 ((1, 21, 2) :: RU0) 13860 21 (by norm_num) WU0_dvd WU0_mean U0_B' U0_small U0_per

set_option maxRecDepth 20000 in
theorem U0_KW : KW WU0 ≤ ((2500821066185807 : ℝ) / 1247400000000000) := by
  simp only [WU0, U0_p, U0_n, mkW, posW, negW, List.map_cons, List.map_nil, List.cons_append, List.nil_append, KW]
  push_cast
  simp only [Real.log_one, lg_4, lg_6, lg_9, lg_10, lg_12, lg_14, lg_15, lg_18, lg_20, lg_21, lg_22, lg_28, lg_30, lg_33, lg_35, lg_36, lg_42, lg_44, lg_45, lg_55, lg_60, lg_63, lg_66, lg_70, lg_77, lg_84, lg_90, lg_99, lg_105, lg_110, lg_126, lg_132, lg_140, lg_154, lg_165, lg_180, lg_198, lg_210, lg_220, lg_231, lg_252, lg_308, lg_315, lg_330, lg_385, lg_396, lg_420, lg_462, lg_495, lg_630, lg_660, lg_693, lg_770, lg_924, lg_990, lg_1155, lg_1260, lg_1386, lg_1540, lg_1980, lg_2310, lg_2772, lg_3465, lg_4620, lg_6930, lg_13860]
  linarith [log2_lo', log2_hi', log3_lo, log3_hi, log5_lo, log5_hi, log7_lo, log7_hi, log11_lo, log11_hi]

theorem U0_abs : absW WU0 ≤ 167 := by
  rw [WU0, absW_mkW]; norm_num [sumN, U0_p, U0_n]

theorem UB_U0 : UB ((210507 : ℝ) / 200000) ((186 : ℝ) / 1) :=
  upper_round WU0 RU0 2 13860 21 (by norm_num) (by norm_num) (by norm_num) WU0_pos WU0_dvd WU0_mean RU0_ok U0_pt
    (G := 0) (E := 0) U0_KW U0_abs (fun N _ => by simp [SR, RU0])
    (by norm_num [rr, rt_21])
    (by norm_num [rr, rt_21])
    (by norm_num) (by norm_num)


end E699N3
end

/-! ### from B3S_L1.lean -/
section
namespace E699N3
open Real Finset

private def L1_p : List (ℕ × ℕ) := [(1, 6), (6, 6), (10, 2), (14, 2), (15, 4), (21, 6), (33, 6), (35, 4), (36, 4), (44, 2), (55, 6), (60, 4), (84, 6), (90, 4), (110, 2), (126, 8), (140, 2), (154, 6), (198, 6), (210, 12), (315, 8), (330, 6), (495, 4), (660, 2), (693, 8), (770, 6), (924, 8), (1155, 14), (1260, 2), (1540, 4), (1980, 8), (2772, 6), (4620, 6), (6930, 8), (13860, 18)]
private def L1_n : List (ℕ × ℕ) := [(2, 6), (3, 6), (5, 6), (7, 6), (11, 6), (12, 2), (18, 6), (30, 4), (42, 8), (63, 2), (66, 4), (70, 4), (99, 2), (105, 10), (132, 6), (165, 10), (180, 6), (220, 4), (231, 4), (252, 8), (385, 6), (420, 6), (630, 8), (990, 14), (1386, 14), (2310, 10), (3465, 6)]
private def WL1 : Weights := mkW L1_p L1_n
private def RL1 : Runs := [(10, 13, 4), (14, 17, 4), (15, 17, 2), (20, 29, 2), (20, 40, 2), (24, 31, 2)]

theorem WL1_pos : ∀ p ∈ WL1, 1 ≤ p.1 := by decide +kernel
theorem WL1_pos0 : ∀ p ∈ WL1, 0 < p.1 := by decide +kernel
theorem WL1_dvd : ∀ p ∈ WL1, p.1 ∣ 13860 := by decide +kernel
theorem WL1_mean : fW WL1 13860 = 0 := by rw [WL1, fW_mkW]; decide +kernel
theorem RL1_ok : ∀ r ∈ RL1, 1 ≤ r.1 ∧ r.1 ≤ r.2.1 := by decide +kernel
theorem RL1_B : ∀ r ∈ RL1, r.2.1 ≤ 40 := by decide +kernel

theorem L1_c0 : loopAll (fun k => Nat.ble (evN L1_p k) (6 + evN L1_n k)) 1980 0 = true := by decide +kernel
theorem L1_c1 : loopAll (fun k => Nat.ble (evN L1_p k) (6 + evN L1_n k)) 1980 1980 = true := by decide +kernel
theorem L1_c2 : loopAll (fun k => Nat.ble (evN L1_p k) (6 + evN L1_n k)) 1980 3960 = true := by decide +kernel
theorem L1_c3 : loopAll (fun k => Nat.ble (evN L1_p k) (6 + evN L1_n k)) 1980 5940 = true := by decide +kernel
theorem L1_c4 : loopAll (fun k => Nat.ble (evN L1_p k) (6 + evN L1_n k)) 1980 7920 = true := by decide +kernel
theorem L1_c5 : loopAll (fun k => Nat.ble (evN L1_p k) (6 + evN L1_n k)) 1980 9900 = true := by decide +kernel
theorem L1_c6 : loopAll (fun k => Nat.ble (evN L1_p k) (6 + evN L1_n k)) 1980 11880 = true := by decide +kernel
theorem L1_per : ∀ k < 13860, fW WL1 k ≤ 6 := by
  intro k hk
  have key : Nat.ble (evN L1_p k) (6 + evN L1_n k) = true := by
    by_cases h0 : k < 1980
    · exact loopAll_sound _ 1980 0 L1_c0 k (by omega) (by omega)
    by_cases h1 : k < 3960
    · exact loopAll_sound _ 1980 1980 L1_c1 k (by omega) (by omega)
    by_cases h2 : k < 5940
    · exact loopAll_sound _ 1980 3960 L1_c2 k (by omega) (by omega)
    by_cases h3 : k < 7920
    · exact loopAll_sound _ 1980 5940 L1_c3 k (by omega) (by omega)
    by_cases h4 : k < 9900
    · exact loopAll_sound _ 1980 7920 L1_c4 k (by omega) (by omega)
    by_cases h5 : k < 11880
    · exact loopAll_sound _ 1980 9900 L1_c5 k (by omega) (by omega)
    exact loopAll_sound _ 1980 11880 L1_c6 k (by omega) (by omega)
  rw [Nat.ble_eq] at key
  rw [WL1, fW_mkW]
  omega

theorem L1_small : ∀ k < 40, 1 ≤ k → fW WL1 k + hR RL1 k ≤ 6 := by decide +kernel
theorem L1_pt : ∀ k, 1 ≤ k → fW WL1 k + hR RL1 k ≤ 6 :=
  lower_pt WL1 RL1 6 13860 40 (by norm_num) WL1_dvd WL1_mean RL1_B L1_small L1_per

set_option maxRecDepth 20000 in
theorem L1_KW : ((247358357375249 : ℝ) / 44550000000000) ≤ KW WL1 := by
  simp only [WL1, L1_p, L1_n, mkW, posW, negW, List.map_cons, List.map_nil, List.cons_append, List.nil_append, KW]
  push_cast
  simp only [Real.log_one, lg_4, lg_6, lg_9, lg_10, lg_12, lg_14, lg_15, lg_18, lg_20, lg_21, lg_22, lg_28, lg_30, lg_33, lg_35, lg_36, lg_42, lg_44, lg_45, lg_55, lg_60, lg_63, lg_66, lg_70, lg_77, lg_84, lg_90, lg_99, lg_105, lg_110, lg_126, lg_132, lg_140, lg_154, lg_165, lg_180, lg_198, lg_210, lg_220, lg_231, lg_252, lg_308, lg_315, lg_330, lg_385, lg_396, lg_420, lg_462, lg_495, lg_630, lg_660, lg_693, lg_770, lg_924, lg_990, lg_1155, lg_1260, lg_1386, lg_1540, lg_1980, lg_2310, lg_2772, lg_3465, lg_4620, lg_6930, lg_13860]
  linarith [log2_lo', log2_hi', log3_lo, log3_hi, log5_lo, log5_hi, log7_lo, log7_hi, log11_lo, log11_hi]

theorem L1_abs : absW WL1 ≤ 380 := by
  rw [WL1, absW_mkW]; norm_num [sumN, L1_p, L1_n]

theorem LB_L1 : LB ((950833 : ℝ) / 1000000) ((339 : ℝ) / 1) :=
  lower_round WL1 RL1 6 13860 (by norm_num) (by norm_num) WL1_pos WL1_dvd WL1_mean RL1_ok L1_pt
    (G := (gainR ((944399 : ℝ) / 1000000) ((210507 : ℝ) / 200000) RL1)) (E := (errR ((944399 : ℝ) / 1000000) ((165 : ℝ) / 1) ((186 : ℝ) / 1) RL1)) L1_KW L1_abs (SR_ge RL1 RL1_ok (L := ((944399 : ℝ) / 1000000)) (U := ((210507 : ℝ) / 200000)) (eL := ((165 : ℝ) / 1)) (eU := ((186 : ℝ) / 1)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) LB_L0 UB_U0)
    (by norm_num [gainR, errR, RL1, rr, rt_1, rt_10, rt_13, rt_14, rt_15, rt_17, rt_19, rt_20, rt_21, rt_23, rt_24, rt_28, rt_29, rt_31, rt_35, rt_36, rt_40])
    (by norm_num [gainR, errR, RL1, rr, rt_1, rt_10, rt_13, rt_14, rt_15, rt_17, rt_19, rt_20, rt_21, rt_23, rt_24, rt_28, rt_29, rt_31, rt_35, rt_36, rt_40])


end E699N3
end

/-! ### from B3S_U1.lean -/
section
namespace E699N3
open Real Finset

private def U1_p : List (ℕ × ℕ) := [(1, 2), (6, 2), (10, 2), (14, 2), (15, 2), (21, 2), (22, 2), (55, 1), (60, 2), (84, 3), (90, 2), (99, 2), (126, 5), (140, 3), (210, 7), (220, 3), (315, 2), (330, 3), (396, 5), (462, 2), (495, 4), (693, 3), (770, 4), (1155, 4), (1260, 3), (1980, 2), (6930, 2)]
private def U1_n : List (ℕ × ℕ) := [(2, 2), (3, 2), (5, 2), (7, 2), (11, 2), (18, 1), (20, 2), (28, 2), (30, 4), (35, 1), (36, 1), (42, 4), (44, 1), (45, 1), (63, 2), (70, 1), (105, 3), (110, 1), (132, 1), (154, 1), (165, 1), (198, 3), (231, 3), (252, 4), (385, 4), (420, 6), (630, 6), (660, 2), (924, 2), (990, 6), (1386, 2), (1540, 1), (2310, 2), (2772, 1), (3465, 6), (4620, 2), (13860, 10)]
private def WU1 : Weights := mkW U1_p U1_n
private def RU1 : Runs := [(13, 35, 2), (17, 36, 1), (23, 35, 1), (23, 36, 1)]

theorem WU1_pos : ∀ p ∈ WU1, 1 ≤ p.1 := by decide +kernel
theorem WU1_pos0 : ∀ p ∈ WU1, 0 < p.1 := by decide +kernel
theorem WU1_dvd : ∀ p ∈ WU1, p.1 ∣ 13860 := by decide +kernel
theorem WU1_mean : fW WU1 13860 = 0 := by rw [WU1, fW_mkW]; decide +kernel
theorem RU1_ok : ∀ r ∈ RU1, 1 ≤ r.1 ∧ r.1 ≤ r.2.1 := by decide +kernel
theorem RU1_B : ∀ r ∈ RU1, r.2.1 ≤ 36 := by decide +kernel

theorem U1_c0 : loopAll (fun k => Nat.ble (evN U1_n k) (evN U1_p k)) 1980 0 = true := by decide +kernel
theorem U1_c1 : loopAll (fun k => Nat.ble (evN U1_n k) (evN U1_p k)) 1980 1980 = true := by decide +kernel
theorem U1_c2 : loopAll (fun k => Nat.ble (evN U1_n k) (evN U1_p k)) 1980 3960 = true := by decide +kernel
theorem U1_c3 : loopAll (fun k => Nat.ble (evN U1_n k) (evN U1_p k)) 1980 5940 = true := by decide +kernel
theorem U1_c4 : loopAll (fun k => Nat.ble (evN U1_n k) (evN U1_p k)) 1980 7920 = true := by decide +kernel
theorem U1_c5 : loopAll (fun k => Nat.ble (evN U1_n k) (evN U1_p k)) 1980 9900 = true := by decide +kernel
theorem U1_c6 : loopAll (fun k => Nat.ble (evN U1_n k) (evN U1_p k)) 1980 11880 = true := by decide +kernel
theorem U1_per : ∀ k < 13860, 0 ≤ fW WU1 k := by
  intro k hk
  have key : Nat.ble (evN U1_n k) (evN U1_p k) = true := by
    by_cases h0 : k < 1980
    · exact loopAll_sound _ 1980 0 U1_c0 k (by omega) (by omega)
    by_cases h1 : k < 3960
    · exact loopAll_sound _ 1980 1980 U1_c1 k (by omega) (by omega)
    by_cases h2 : k < 5940
    · exact loopAll_sound _ 1980 3960 U1_c2 k (by omega) (by omega)
    by_cases h3 : k < 7920
    · exact loopAll_sound _ 1980 5940 U1_c3 k (by omega) (by omega)
    by_cases h4 : k < 9900
    · exact loopAll_sound _ 1980 7920 U1_c4 k (by omega) (by omega)
    by_cases h5 : k < 11880
    · exact loopAll_sound _ 1980 9900 U1_c5 k (by omega) (by omega)
    exact loopAll_sound _ 1980 11880 U1_c6 k (by omega) (by omega)
  rw [Nat.ble_eq] at key
  rw [WU1, fW_mkW]
  omega

theorem U1_small : ∀ k < 36, 1 ≤ k → hR ((1, 28, 2) :: RU1) k ≤ fW WU1 k := by decide +kernel
theorem U1_B' : ∀ r ∈ ((1, 28, 2) :: RU1 : Runs), r.2.1 ≤ 36 := by decide +kernel
theorem U1_pt : ∀ k, 1 ≤ k → hR ((1, 28, 2) :: RU1) k ≤ fW WU1 k :=
  upper_pt WU1 ((1, 28, 2) :: RU1) 13860 36 (by norm_num) WU1_dvd WU1_mean U1_B' U1_small U1_per

set_option maxRecDepth 20000 in
theorem U1_KW : KW WU1 ≤ ((60958668425633 : ℝ) / 28350000000000) := by
  simp only [WU1, U1_p, U1_n, mkW, posW, negW, List.map_cons, List.map_nil, List.cons_append, List.nil_append, KW]
  push_cast
  simp only [Real.log_one, lg_4, lg_6, lg_9, lg_10, lg_12, lg_14, lg_15, lg_18, lg_20, lg_21, lg_22, lg_28, lg_30, lg_33, lg_35, lg_36, lg_42, lg_44, lg_45, lg_55, lg_60, lg_63, lg_66, lg_70, lg_77, lg_84, lg_90, lg_99, lg_105, lg_110, lg_126, lg_132, lg_140, lg_154, lg_165, lg_180, lg_198, lg_210, lg_220, lg_231, lg_252, lg_308, lg_315, lg_330, lg_385, lg_396, lg_420, lg_462, lg_495, lg_630, lg_660, lg_693, lg_770, lg_924, lg_990, lg_1155, lg_1260, lg_1386, lg_1540, lg_1980, lg_2310, lg_2772, lg_3465, lg_4620, lg_6930, lg_13860]
  linarith [log2_lo', log2_hi', log3_lo, log3_hi, log5_lo, log5_hi, log7_lo, log7_hi, log11_lo, log11_hi]

theorem U1_abs : absW WU1 ≤ 173 := by
  rw [WU1, absW_mkW]; norm_num [sumN, U1_p, U1_n]

theorem UB_U1 : UB ((65269 : ℝ) / 62500) ((539 : ℝ) / 1) :=
  upper_round WU1 RU1 2 13860 28 (by norm_num) (by norm_num) (by norm_num) WU1_pos WU1_dvd WU1_mean RU1_ok U1_pt
    (G := (gainR ((950833 : ℝ) / 1000000) ((210507 : ℝ) / 200000) RU1)) (E := (errR ((950833 : ℝ) / 1000000) ((339 : ℝ) / 1) ((186 : ℝ) / 1) RU1)) U1_KW U1_abs (SR_ge RU1 RU1_ok (L := ((950833 : ℝ) / 1000000)) (U := ((210507 : ℝ) / 200000)) (eL := ((339 : ℝ) / 1)) (eU := ((186 : ℝ) / 1)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) LB_L1 UB_U0)
    (by norm_num [gainR, errR, RU1, rr, rt_1, rt_10, rt_13, rt_14, rt_15, rt_17, rt_19, rt_20, rt_21, rt_23, rt_24, rt_28, rt_29, rt_31, rt_35, rt_36, rt_40])
    (by norm_num [gainR, errR, RU1, rr, rt_1, rt_10, rt_13, rt_14, rt_15, rt_17, rt_19, rt_20, rt_21, rt_23, rt_24, rt_28, rt_29, rt_31, rt_35, rt_36, rt_40])
    (by norm_num) (by norm_num)


end E699N3
end

/-! ### from B3Luc.lean -/
section
/-! Primality certificates checked by the kernel: Lucas (7-smooth `p - 1`) and trial division. -/

namespace E699Luc

/-- Binary modular exponentiation with fuel. -/
private def pm : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, m => 1 % m
  | f + 1, b, e, m =>
    if e = 0 then 1 % m
    else if e % 2 = 1 then (pm f (b * b % m) (e / 2) m) * b % m
    else pm f (b * b % m) (e / 2) m

theorem pm_eq : ∀ (f b e m : ℕ), e < 2 ^ f → pm f b e m = b ^ e % m
  | 0, b, e, m, h => by
    have : e = 0 := by simpa using h
    subst this; simp [pm]
  | f + 1, b, e, m, h => by
    have ih := pm_eq f (b * b % m) (e / 2) m (by rw [pow_succ] at h; omega)
    have key : b ^ e = (b * b) ^ (e / 2) * b ^ (e % 2) := by
      rw [← pow_two, ← pow_mul, ← pow_add]; congr 1; omega
    unfold pm
    split_ifs with h0 h1
    · subst h0; simp
    · rw [ih, key, h1, pow_one, ← Nat.pow_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    · have h2 : e % 2 = 0 := by omega
      rw [ih, key, h2, pow_zero, mul_one, ← Nat.pow_mod]

private def lucOK (p a e2 e3 e5 e7 : ℕ) : Bool :=
  decide (3 ≤ p) && decide (p - 1 = 2 ^ e2 * 3 ^ e3 * 5 ^ e5 * 7 ^ e7) &&
  decide (p < 2 ^ 64) && (pm 64 a (p - 1) p == 1) &&
  (pm 64 a ((p - 1) / 2) p != 1) &&
  (decide (¬ 3 ∣ p - 1) || (pm 64 a ((p - 1) / 3) p != 1)) &&
  (decide (¬ 5 ∣ p - 1) || (pm 64 a ((p - 1) / 5) p != 1)) &&
  (decide (¬ 7 ∣ p - 1) || (pm 64 a ((p - 1) / 7) p != 1))

theorem smooth_prime {q e2 e3 e5 e7 : ℕ} (hq : q.Prime) (h : q ∣ 2 ^ e2 * 3 ^ e3 * 5 ^ e5 * 7 ^ e7) :
    q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 := by
  rcases (Nat.Prime.dvd_mul hq).1 h with h | h
  · rcases (Nat.Prime.dvd_mul hq).1 h with h | h
    · rcases (Nat.Prime.dvd_mul hq).1 h with h | h
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).1 (hq.dvd_of_dvd_pow h))
      · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).1 (hq.dvd_of_dvd_pow h)))
    · exact Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_five).1 (hq.dvd_of_dvd_pow h))))
  · exact Or.inr (Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hq (by norm_num)).1 (hq.dvd_of_dvd_pow h))))

theorem zmod_pow_eq_one {p a k : ℕ} (hp : 2 ≤ p) :
    ((a : ZMod p) ^ k = 1) ↔ a ^ k % p = 1 := by
  rw [← Nat.cast_pow, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega : 1 < p)]

theorem lucOK_sound {p a e2 e3 e5 e7 : ℕ} (h : lucOK p a e2 e3 e5 e7 = true) : p.Prime := by
  simp only [lucOK, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq,
    bne_iff_ne, ne_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h3, hfac⟩, h64⟩, h1⟩, h2⟩, h3'⟩, h5⟩, h7⟩ := h
  have hp2 : 2 ≤ p := by omega
  have hlt : ∀ k, k ≤ p - 1 → k < 2 ^ 64 := fun k hk => by omega
  rw [pm_eq 64 _ _ _ (hlt _ le_rfl)] at h1
  rw [pm_eq 64 _ _ _ (hlt _ (Nat.div_le_self _ _))] at h2
  apply lucas_primality p (a : ZMod p) ((zmod_pow_eq_one hp2).2 h1)
  intro q hq hqd
  rw [Ne, zmod_pow_eq_one hp2]
  rw [hfac] at hqd
  rcases smooth_prime hq hqd with rfl | rfl | rfl | rfl
  · exact h2
  · rw [← hfac] at hqd
    rcases h3' with h | h
    · exact absurd hqd h
    · rwa [pm_eq 64 _ _ _ (hlt _ (Nat.div_le_self _ _))] at h
  · rw [← hfac] at hqd
    rcases h5 with h | h
    · exact absurd hqd h
    · rwa [pm_eq 64 _ _ _ (hlt _ (Nat.div_le_self _ _))] at h
  · rw [← hfac] at hqd
    rcases h7 with h | h
    · exact absurd hqd h
    · rwa [pm_eq 64 _ _ _ (hlt _ (Nat.div_le_self _ _))] at h

/-- Trial division up to `√p`, checked by the kernel. -/
private def primeB (p : ℕ) : Bool :=
  decide (2 ≤ p) && (List.range' 2 (Nat.sqrt p - 1)).all (fun m => p % m != 0)

theorem primeB_sound {p : ℕ} (h : primeB p = true) : p.Prime := by
  simp only [primeB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range'_1,
    bne_iff_ne, ne_eq] at h
  obtain ⟨h2, h⟩ := h
  rw [Nat.prime_def_le_sqrt]
  refine ⟨h2, fun m hm2 hms hd => ?_⟩
  exact h m ⟨hm2, by omega⟩ (Nat.mod_eq_zero_of_dvd hd)

end E699Luc
end

/-! ### from B3Win10.lean -/
section
/-! Erdős 699 band j ≤ 3i: a prime in (x, 10x/9] for every x ≥ 8000 (Grok Bot). -/

namespace E699N3
open Real

private def smallC10 : List ℕ := [8887, 9871, 10957, 12163, 13513, 15013, 16673, 18523, 20563, 22817, 25349, 28163, 31277, 34747, 38603, 42863, 47623, 52903, 58771, 65293, 72547, 80603, 89533, 99469, 110503, 122777, 136417, 151573, 168409, 187111, 207877, 230969, 256609, 285121, 316801, 351991, 391073, 434521, 482789, 536423, 596021, 662231, 735809, 817561, 908381]

theorem smallC10_ok : smallC10.all E699Luc.primeB = true := by decide +kernel

theorem smallC10_prime : ∀ p ∈ smallC10, p.Prime :=
  fun p hp => E699Luc.primeB_sound (List.all_eq_true.1 smallC10_ok p hp)

private def lucC10 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(1008421, 10, 2, 1, 1, 5), (1120001, 3, 8, 0, 4, 1), (1190701, 11, 2, 5, 2, 2), (1323001, 34, 3, 3, 3, 2), (1451521, 13, 9, 4, 1, 1), (1543501, 13, 2, 2, 3, 3), (1693441, 17, 8, 3, 1, 2), (1881601, 11, 9, 1, 2, 2), (2073601, 7, 10, 4, 2, 0), (2296351, 6, 1, 8, 2, 1), (2551501, 11, 2, 6, 3, 1), (2800001, 3, 7, 0, 5, 1), (3072001, 37, 13, 1, 3, 0), (3333961, 17, 3, 5, 1, 3), (3686401, 14, 14, 2, 2, 0), (4082401, 53, 5, 6, 2, 1), (4480001, 3, 10, 0, 4, 1), (4960117, 6, 2, 11, 0, 1), (5488001, 3, 7, 0, 3, 3), (5904901, 2, 2, 10, 2, 0), (6561001, 11, 3, 8, 3, 0), (7290001, 14, 4, 6, 4, 0), (7779241, 11, 3, 4, 1, 4), (8640001, 11, 9, 3, 4, 0), (9375001, 7, 3, 1, 8, 0), (10125001, 7, 3, 4, 6, 0), (11200001, 3, 9, 0, 5, 1), (12441601, 11, 11, 5, 2, 0), (13778101, 18, 2, 9, 2, 1), (15240961, 11, 8, 5, 1, 2), (16796161, 13, 9, 8, 1, 0), (18144001, 13, 8, 4, 3, 1), (20160001, 34, 9, 2, 4, 1), (22127617, 5, 10, 2, 0, 4), (24576001, 11, 16, 1, 3, 0), (27227341, 2, 2, 4, 1, 5), (30105601, 17, 13, 1, 2, 2), (33177601, 26, 14, 4, 2, 0), (35389441, 7, 18, 3, 1, 0), (39191041, 11, 9, 7, 1, 1), (41990401, 11, 8, 8, 2, 0), (45722881, 11, 8, 6, 1, 2), (50803201, 17, 9, 4, 2, 2), (56448001, 23, 10, 2, 3, 2), (62500001, 6, 5, 0, 9, 0), (66679201, 22, 5, 5, 2, 3), (73811251, 2, 1, 10, 4, 0), (82012501, 14, 2, 8, 5, 0), (90037501, 2, 2, 1, 5, 4), (100018801, 19, 4, 6, 2, 3), (111132001, 13, 5, 4, 3, 3), (122472001, 13, 6, 7, 3, 1), (135475201, 31, 12, 3, 2, 2), (150028201, 13, 3, 7, 2, 3), (162000001, 23, 7, 4, 6, 0), (179159041, 7, 14, 7, 1, 0), (196875001, 19, 3, 2, 8, 1), (217728001, 11, 10, 5, 3, 1), (240100001, 3, 5, 0, 5, 4), (265781251, 2, 1, 5, 7, 1), (294122501, 2, 2, 0, 4, 6), (322694401, 17, 8, 1, 2, 5), (355622401, 22, 9, 4, 2, 3), (393750001, 11, 4, 2, 8, 1), (432000001, 14, 10, 3, 6, 0), (478296901, 2, 2, 14, 2, 0), (529420501, 10, 2, 2, 3, 6), (588000001, 17, 8, 1, 6, 2), (653184001, 11, 10, 6, 3, 1), (725760001, 11, 11, 4, 4, 1), (800483797, 2, 2, 5, 0, 7), (889426441, 22, 3, 3, 1, 7), (984375001, 34, 3, 2, 9, 1), (1093705579, 7, 1, 13, 0, 3), (1210104001, 13, 6, 2, 3, 5), (1344252673, 5, 8, 7, 0, 4), (1492992001, 11, 14, 6, 3, 0), (1652195329, 26, 15, 1, 0, 5), (1835008001, 6, 21, 0, 3, 1), (2016000001, 23, 11, 2, 6, 1), (2239488001, 17, 13, 7, 3, 0), (2477260801, 17, 19, 3, 2, 1), (2717908993, 5, 25, 4, 0, 0), (3010560001, 26, 15, 1, 4, 2), (3333197953, 10, 7, 12, 0, 2), (3687936001, 19, 12, 1, 3, 4), (4082400001, 37, 8, 6, 5, 1), (4517721601, 11, 9, 1, 2, 6), (4941258001, 17, 4, 1, 3, 7), (5486745601, 22, 11, 7, 2, 2), (6000000001, 19, 10, 1, 9, 0), (6644531251, 3, 1, 5, 9, 1), (7318708993, 5, 8, 5, 0, 6), (8128512001, 19, 14, 4, 3, 2), (9000000001, 13, 9, 2, 9, 0), (9924365431, 12, 1, 10, 1, 5), (10886400001, 17, 11, 5, 5, 1), (12055837501, 2, 2, 9, 5, 2), (13276569601, 19, 13, 3, 2, 4), (14702763601, 43, 4, 7, 2, 5), (15946875001, 13, 3, 6, 8, 1), (17718750001, 22, 4, 4, 9, 1)]

set_option maxRecDepth 100000 in
theorem lucC10_ok : lucC10.all (fun t => E699Luc.lucOK t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2) = true := by
  decide +kernel

theorem lucC10_prime : ∀ p ∈ lucC10.map (·.1), p.Prime := by
  intro p hp
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hp
  exact E699Luc.lucOK_sound (List.all_eq_true.1 lucC10_ok t ht)

private def chain10 : List ℕ := smallC10 ++ lucC10.map (·.1)

theorem chain10_prime : ∀ p ∈ chain10, p.Prime := by
  intro p hp
  rcases List.mem_append.1 hp with h | h
  · exact smallC10_prime p h
  · exact lucC10_prime p h

set_option maxRecDepth 100000 in
theorem chain10_chain : chainR 10 9 8000 chain10 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem chain10_last : 17718750001 ∈ chain10 := by decide +kernel

theorem nagura10_mid (N : ℕ) (h1 : 8000 ≤ N) (h2 : N < 17179869184) :
    ∃ p, p.Prime ∧ N < p ∧ 9 * p ≤ 10 * N :=
  chainR_cover 10 9 chain10 8000 chain10_prime chain10_chain N h1 ⟨_, chain10_last, by omega⟩

theorem nagura10_large (hL : LB ((950833 : ℝ) / 1000000) 339) (hU : UB ((65269 : ℝ) / 62500) 539)
    (N : ℕ) (hN : 17179869184 ≤ N) : ∃ p, p.Prime ∧ N < p ∧ 9 * p ≤ 10 * N := by
  by_contra hcon
  push_neg at hcon
  set M := 10 * N / 9 with hMdef
  have hNM : N ≤ M := by omega
  have hth : Chebyshev.theta M = Chebyshev.theta N :=
    theta_eq_of_no_prime N M hNM (fun p hp hlt => by have := hcon p hp hlt; omega)
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast (show 1 ≤ M by omega)
  have h1 := Chebyshev.psi_sub_theta_le hM1
  have h2 := Chebyshev.theta_le_psi (N : ℝ)
  rw [psi_nat] at h1 h2
  have hLM := hL M
  have hUN := hU N
  have hN0 : (17179869184 : ℝ) ≤ N := by exact_mod_cast hN
  set s := Real.sqrt (N : ℝ) with hs
  have hsN : (N : ℝ) = s ^ 2 := (Real.sq_sqrt (by linarith)).symm
  have hs4 : (131072 : ℝ) ≤ s := by
    rw [hs]; exact Real.le_sqrt_of_sq_le (by norm_num; linarith)
  have hMge : (10 * N - 8 : ℝ) / 9 ≤ M := by
    have : 10 * N ≤ 9 * M + 8 := by omega
    have : (10 : ℝ) * N ≤ 9 * M + 8 := by exact_mod_cast this
    linarith
  have hMle : (M : ℝ) ≤ 10 / 9 * N := by
    have : 9 * M ≤ 10 * N := by omega
    have : (9 : ℝ) * M ≤ 10 * N := by exact_mod_cast this
    linarith
  have hsqM : Real.sqrt (M : ℝ) ≤ ((10541 : ℝ) / 10000) * s :=
    sqrt_le_mul _ _ _ (by norm_num) (by nlinarith)
  have hlogM2 : Real.log M ≤ Real.log 2 + Real.log N := by
    have : M ≤ 2 * N := by omega
    have h := log_nat_mono this
    push_cast at h
    rwa [Real.log_mul (by norm_num) (by positivity)] at h
  have hspos : 0 < s := by linarith
  have hlogN : Real.log N = 2 * Real.log s := by
    rw [hsN, Real.log_pow]; push_cast; ring
  have hlogs0 : Real.log 131072 = 17 * Real.log 2 := by
    rw [show (131072 : ℝ) = 2 ^ 17 by norm_num, Real.log_pow]; push_cast; ring
  have hlogs : Real.log s ≤ Real.log 131072 + (s / 131072 - 1) := by
    have h := Real.log_le_sub_one_of_pos (show 0 < s / 131072 by positivity)
    rw [Real.log_div hspos.ne' (by norm_num)] at h
    linarith
  have hlogMb : Real.log M ≤ 23 + s / 65536 := by
    linarith [log2_hi']
  have hlogM0 : 0 ≤ Real.log M := Real.log_nonneg hM1
  have hprod : Real.sqrt (M : ℝ) * Real.log M ≤ (((10541 : ℝ) / 10000) * s) * (23 + s / 65536) :=
    mul_le_mul hsqM hlogMb hlogM0 (by positivity)
  have hsqM0 : 0 ≤ Real.sqrt (M : ℝ) := Real.sqrt_nonneg _
  have hSN : S N ≤ (65269 : ℝ) / 62500 * s ^ 2 + 539 * s := by rw [← hsN]; exact hUN
  have hSM : (950833 : ℝ) / 1000000 * M - 339 * ((10541 : ℝ) / 10000 * s) ≤ S M := by
    nlinarith
  have hkey : S M ≤ S N + 2 * ((((10541 : ℝ) / 10000) * s) * (23 + s / 65536)) := by
    have : Chebyshev.theta (M : ℝ) = Chebyshev.theta (N : ℝ) := hth
    linarith
  have hMs : (10 * s ^ 2 - 8 : ℝ) / 9 ≤ M := by rw [← hsN]; exact hMge
  have hss : 131072 * s ≤ s * s := by nlinarith
  nlinarith

theorem nagura10 (hL : LB ((950833 : ℝ) / 1000000) 339) (hU : UB ((65269 : ℝ) / 62500) 539)
    (N : ℕ) (hN : 8000 ≤ N) : ∃ p, p.Prime ∧ N < p ∧ 9 * p ≤ 10 * N := by
  by_cases h : N < 17179869184
  · exact nagura10_mid N hN h
  · exact nagura10_large hL hU N (by omega)

end E699N3
end

/-! ### from B3Lem.lean -/
section
/-! Erdős 699, band j ≤ 3i: shared lemmas.
Copied (with credit) from the R3 development: binomial lemmas from Erdos699.erdos_699.R1
(@marcusbuffett, Paul Lee), six_step/prime_bound and the midpoint inequality from @witeg4,
window lemma idea from MaxDKaos (erdosproblems.com forum). -/

namespace E699B3


/-- For `j ≤ n`: `j(j-1)⋯(j-i+1) · n^i ≤ n(n-1)⋯(n-i+1) · j^i`. -/
theorem descFactorial_mul_pow_le {j n : ℕ} (hjn : j ≤ n) :
    ∀ i : ℕ, j.descFactorial i * n ^ i ≤ n.descFactorial i * j ^ i
  | 0 => by simp
  | i + 1 => by
    have ih := descFactorial_mul_pow_le hjn i
    have key : (j - i) * n ≤ (n - i) * j := by
      rw [Nat.sub_mul, Nat.sub_mul, Nat.mul_comm n j]
      exact Nat.sub_le_sub_left (Nat.mul_le_mul_left i hjn) _
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ, pow_succ, pow_succ]
    calc (j - i) * j.descFactorial i * (n ^ i * n)
        = ((j - i) * n) * (j.descFactorial i * n ^ i) := by ring
      _ ≤ ((n - i) * j) * (n.descFactorial i * j ^ i) := Nat.mul_le_mul key ih
      _ = (n - i) * n.descFactorial i * (j ^ i * j) := by ring

/-- For `j ≤ n`: `C(j, i) · n^i ≤ C(n, i) · j^i`, i.e. `C(n, i) / C(j, i) ≥ (n / j)^i`. -/
theorem choose_mul_pow_le {i j n : ℕ} (hjn : j ≤ n) :
    j.choose i * n ^ i ≤ n.choose i * j ^ i := by
  have h := descFactorial_mul_pow_le hjn i
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose,
    Nat.mul_assoc, Nat.mul_assoc] at h
  exact Nat.le_of_mul_le_mul_left h (Nat.factorial_pos i)

/-- The identity `C(n, j) C(j, i) = C(n, i) C(n - i, j - i)` gives
`C(n, i) ∣ gcd(C(n, i), C(n, j)) · C(j, i)` (Erdős and Szekeres). -/
theorem choose_dvd_gcd_mul {n i j : ℕ} (hij : i ≤ j) :
    n.choose i ∣ Nat.gcd (n.choose i) (n.choose j) * j.choose i := by
  rw [← Nat.gcd_mul_right]
  refine Nat.dvd_gcd (Nat.dvd_mul_right _ _) ?_
  rw [Nat.choose_mul (n := n) hij]
  exact Nat.dvd_mul_right _ _

/-- A divisor `g` of `C(n, i)`, with `i ≤ n`, is at most `n ^ ω(g)`, because
`p ^ v_p(C(n, i)) ≤ n` for every prime `p` (Kummer). -/
theorem le_pow_card_of_dvd_choose {g n i : ℕ} (hn : n ≠ 0) (hg : g ≠ 0) (hin : i ≤ n)
    (hdvd : g ∣ n.choose i) : g ≤ n ^ g.primeFactors.card := by
  have hc : n.choose i ≠ 0 := (Nat.choose_pos hin).ne'
  calc g = g.factorization.prod (fun p k => p ^ k) := (Nat.prod_factorization_pow_eq_self hg).symm
    _ = ∏ p ∈ g.primeFactors, p ^ g.factorization p := by
        rw [Finsupp.prod, Nat.support_factorization]
    _ ≤ ∏ _p ∈ g.primeFactors, n := by
        refine Finset.prod_le_prod (by intros; exact Nat.zero_le _) (fun p hp => ?_)
        have hp' : p.Prime := Nat.prime_of_mem_primeFactors hp
        calc p ^ g.factorization p ≤ p ^ (n.choose i).factorization p :=
              Nat.pow_le_pow_right hp'.pos ((Nat.factorization_le_iff_dvd hg hc).2 hdvd p)
          _ ≤ p ^ Nat.log p n := Nat.pow_le_pow_right hp'.pos Nat.factorization_choose_le_log
          _ ≤ n := Nat.pow_log_le_self p hn
    _ = n ^ g.primeFactors.card := Finset.prod_const n

/-- A set of primes below `i` has at most `i / 2` elements: `p ↦ (p - 1) / 2` is injective on
primes and maps those below `i` into `[0, i / 2)`. -/
theorem two_mul_card_le {s : Finset ℕ} {i : ℕ} (hs : ∀ p ∈ s, p.Prime ∧ p < i) :
    2 * s.card ≤ i := by
  have h : s.card ≤ (Finset.range (i / 2)).card := by
    refine Finset.card_le_card_of_injOn (fun p => (p - 1) / 2) ?_ ?_
    · intro p hp
      have hp' : p ∈ s := by simpa using hp
      obtain ⟨hpp, hpi⟩ := hs p hp'
      have := hpp.two_le
      simp only [Finset.coe_range, Set.mem_Iio]
      omega
    · intro p hp q hq hpq
      have hp' : p ∈ s := by simpa using hp
      have hq' : q ∈ s := by simpa using hq
      obtain ⟨hpp, -⟩ := hs p hp'
      obtain ⟨hqp, -⟩ := hs q hq'
      have h2p := hpp.two_le
      have h2q := hqp.two_le
      have hop := hpp.eq_two_or_odd
      have hoq := hqp.eq_two_or_odd
      simp only at hpq
      omega
  simp only [Finset.card_range] at h
  omega


theorem dvd_choose_of_digit {n k p e : ℕ} (hp : p.Prime) (hk : k ≤ n)
    (he : 0 < e) (hw : n % p ^ e < k % p ^ e) : p ∣ n.choose k := by
  have hc : p ^ e ≤ k % p ^ e + (n-k) % p ^ e := by
    by_contra! h
    have hr := Nat.add_mod k (n-k) (p ^ e)
    rw [Nat.add_sub_of_le hk, Nat.mod_eq_of_lt h] at hr
    exact (Nat.not_le_of_lt hw) (hr ▸ Nat.le_add_right _ _)
  apply Nat.dvd_of_factorization_pos
  rw [Nat.factorization_choose hp hk (b := max e (Nat.log p n) + 1) (by omega)]
  apply Nat.ne_of_gt
  apply Finset.card_pos.mpr
  exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨he, by omega⟩, hc⟩⟩


lemma six_step (m : ℕ) : Nat.primeCounting' (6*(m+1)+5) ≤ Nat.primeCounting' (6*m+5)+2 := by
  let a := 6*m+5
  have no (v p : ℕ) (hp : 1 < p) (hlt : p < v) (hd : p ∣ v) : ¬v.Prime := by
    intro hv
    rcases (Nat.dvd_prime hv).mp hd with h|h <;> omega
  have h1 : ¬Nat.Prime (a+1) := no _ 2 (by omega) (by dsimp [a]; omega) (by dsimp [a]; omega)
  have h3 : ¬Nat.Prime (a+3) := no _ 2 (by omega) (by dsimp [a]; omega) (by dsimp [a]; omega)
  have h4 : ¬Nat.Prime (a+4) := no _ 3 (by omega) (by dsimp [a]; omega) (by dsimp [a]; omega)
  have h5 : ¬Nat.Prime (a+5) := no _ 2 (by omega) (by dsimp [a]; omega) (by dsimp [a]; omega)
  change Nat.count Nat.Prime (6*(m+1)+5) ≤ Nat.count Nat.Prime a + 2
  rw [show 6*(m+1)+5=a+6 by dsimp [a]; omega]
  iterate 6 rw [Nat.count_succ]
  split_ifs <;> omega

theorem prime_bound {i : ℕ} (hi : 33 ≤ i) : 3*Nat.primeCounting' i ≤ i := by
  have base (m : ℕ) : Nat.primeCounting' (6*(m+6)+5) ≤ 2*(m+6) := by
    induction m with
    | zero => decide
    | succ m ih =>
      have h := six_step (m+6)
      rw [show m+6+1=m+1+6 by omega] at h
      omega
  by_cases hm : 36 ≤ i
  · have h := base (i/6-6)
    rw [Nat.sub_add_cancel (by omega : 6 ≤ i/6)] at h
    have h' := Nat.monotone_primeCounting' (show i ≤ 6*(i/6)+5 by omega)
    omega
  · interval_cases i <;> decide



/-- Counting: a counterexample forces `n^i ≤ n^c · j^i` for some `c` with `2c ≤ i` and
`c ≤ π'(i)` (c = number of prime factors of the gcd, all below `i`). -/
theorem counting {n i j : ℕ} (hi : 1 ≤ i) (hij : i < j) (hjn : j ≤ n / 2)
    (hcon : ∀ p : ℕ, p.Prime → i ≤ p → ¬ p ∣ Nat.gcd (n.choose i) (n.choose j)) :
    ∃ c : ℕ, 2 * c ≤ i ∧ c ≤ Nat.primeCounting' i ∧ n ^ i ≤ n ^ c * j ^ i := by
  have hjn' : j ≤ n := le_trans hjn (Nat.div_le_self n 2)
  have hin : i ≤ n := by omega
  have hn0 : n ≠ 0 := by omega
  have hA : 0 < n.choose i := Nat.choose_pos hin
  have hB : 0 < j.choose i := Nat.choose_pos hij.le
  set g := Nat.gcd (n.choose i) (n.choose j) with hg_def
  have hg0 : g ≠ 0 := (Nat.gcd_pos_of_pos_left _ hA).ne'
  have h1 : n.choose i ≤ g * j.choose i :=
    Nat.le_of_dvd (Nat.mul_pos (Nat.pos_of_ne_zero hg0) hB) (choose_dvd_gcd_mul hij.le)
  have h3 : g ≤ n ^ g.primeFactors.card :=
    le_pow_card_of_dvd_choose hn0 hg0 hin (Nat.gcd_dvd_left _ _)
  have hlt : ∀ p ∈ g.primeFactors, p.Prime ∧ p < i := by
    intro p hp
    refine ⟨Nat.prime_of_mem_primeFactors hp, ?_⟩
    by_contra hpi
    exact hcon p (Nat.prime_of_mem_primeFactors hp) (not_lt.1 hpi)
      (Nat.dvd_of_mem_primeFactors hp)
  refine ⟨g.primeFactors.card, two_mul_card_le hlt, ?_, ?_⟩
  · rw [← Nat.primesBelow_card_eq_primeCounting']
    apply Finset.card_le_card
    intro p hp
    obtain ⟨hpp, hpi⟩ := hlt p hp
    exact Nat.mem_primesBelow.mpr ⟨hpi, hpp⟩
  · have h2 := choose_mul_pow_le (i := i) hjn'
    have h4 : j.choose i * n ^ i ≤ j.choose i * (n ^ g.primeFactors.card * j ^ i) :=
      calc j.choose i * n ^ i ≤ n.choose i * j ^ i := h2
        _ ≤ g * j.choose i * j ^ i := Nat.mul_le_mul_right _ h1
        _ ≤ n ^ g.primeFactors.card * j.choose i * j ^ i :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h3)
        _ = j.choose i * (n ^ g.primeFactors.card * j ^ i) := by ring
    exact Nat.le_of_mul_le_mul_left h4 hB

theorem sq_bound {n i j c : ℕ} (hn : 0 < n) (hi : 1 ≤ i) (hc : 2 * c ≤ i)
    (h : n ^ i ≤ n ^ c * j ^ i) : n ≤ j ^ 2 := by
  have h6 : n ^ i * n ^ i ≤ n ^ i * (j ^ 2) ^ i :=
    calc n ^ i * n ^ i ≤ (n ^ c * j ^ i) * (n ^ c * j ^ i) := Nat.mul_le_mul h h
      _ = n ^ (2 * c) * (j ^ 2) ^ i := by ring
      _ ≤ n ^ i * (j ^ 2) ^ i := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hn hc)
  have h7 : n ^ i ≤ (j ^ 2) ^ i := Nat.le_of_mul_le_mul_left h6 (Nat.pow_pos hn)
  exact (Nat.pow_le_pow_iff_left (by omega)).1 h7

theorem cube_bound {n i j c : ℕ} (hn : 0 < n) (hi : 1 ≤ i) (hc : 3 * c ≤ i)
    (h : n ^ i ≤ n ^ c * j ^ i) : n ^ 2 ≤ j ^ 3 := by
  have h6 : n ^ i * (n ^ 2) ^ i ≤ n ^ i * (j ^ 3) ^ i :=
    calc n ^ i * (n ^ 2) ^ i = n ^ i * n ^ i * n ^ i := by ring
      _ ≤ (n ^ c * j ^ i) * (n ^ c * j ^ i) * (n ^ c * j ^ i) :=
          Nat.mul_le_mul (Nat.mul_le_mul h h) h
      _ = n ^ (3 * c) * (j ^ 3) ^ i := by ring
      _ ≤ n ^ i * (j ^ 3) ^ i := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hn hc)
  have h7 : (n ^ 2) ^ i ≤ (j ^ 3) ^ i := Nat.le_of_mul_le_mul_left h6 (Nat.pow_pos hn)
  exact (Nat.pow_le_pow_iff_left (by omega)).1 h7

/-- Window lemma: a prime in `(n - i, n]` divides both coefficients. -/
theorem window {n i j q : ℕ} (hi : 1 ≤ i) (hij : i < j) (hjn : j ≤ n / 2) (hq : q.Prime)
    (hqn : q ≤ n) (hwin : n < q + i) :
    ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j) := by
  have hjq : j < q := by omega
  have hnq : n % q = n - q := by
    rw [Nat.mod_eq_sub_mod hqn, Nat.mod_eq_of_lt (by omega)]
  refine ⟨q, hq, by omega, Nat.dvd_gcd ?_ ?_⟩
  · refine dvd_choose_of_digit (e := 1) hq (by omega) one_pos ?_
    rw [pow_one, hnq, Nat.mod_eq_of_lt (by omega)]; omega
  · refine dvd_choose_of_digit (e := 1) hq (by omega) one_pos ?_
    rw [pow_one, hnq, Nat.mod_eq_of_lt hjq]; omega

/-- Boolean search for a base-p carry position. -/
private def carryB (n k p : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, pe => decide (n % pe < k % pe) || carryB n k p f (pe * p)

theorem carryB_sound {n k p : ℕ} : ∀ (f e : ℕ), 0 < e → carryB n k p f (p ^ e) = true →
    ∃ e', 0 < e' ∧ n % p ^ e' < k % p ^ e'
  | 0, e, _, h => by simp [carryB] at h
  | f + 1, e, he, h => by
    simp only [carryB, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with h | h
    · exact ⟨e, he, h⟩
    · rw [← pow_succ] at h
      exact carryB_sound f (e + 1) (by omega) h

private def witnessB (L : List ℕ) (n i j : ℕ) : Bool :=
  L.any fun p => decide (i ≤ p) && carryB n i p 14 (p ^ 1) && carryB n j p 14 (p ^ 1)

theorem witnessB_sound {L : List ℕ} (hL : ∀ p ∈ L, p.Prime) {n i j : ℕ} (hin : i ≤ n)
    (hjn : j ≤ n) (h : witnessB L n i j = true) :
    ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j) := by
  simp only [witnessB, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨p, hp, ⟨hip, hci⟩, hcj⟩ := h
  obtain ⟨a, ha, ha'⟩ := carryB_sound 14 1 one_pos hci
  obtain ⟨b, hb, hb'⟩ := carryB_sound 14 1 one_pos hcj
  exact ⟨p, hL p hp, hip, Nat.dvd_gcd (dvd_choose_of_digit (hL p hp) hin ha ha')
    (dvd_choose_of_digit (hL p hp) hjn hb hb')⟩

/-- All consecutive pairs of a list satisfy `P`. -/
private def pairsAll (P : ℕ → ℕ → Bool) : List ℕ → Bool
  | a :: b :: rest => P a b && pairsAll P (b :: rest)
  | _ => true

theorem cover (P : ℕ → ℕ → Bool) (n : ℕ) : ∀ (L : List ℕ) (a : ℕ), pairsAll P (a :: L) = true →
    a ≤ n → (∃ b ∈ L, n < b) → ∃ a' ∈ a :: L, ∃ b, a' ≤ n ∧ n < b ∧ P a' b = true
  | [], a, _, _, ⟨b, hb, _⟩ => by simp at hb
  | b :: rest, a, h, han, hex => by
    simp only [pairsAll, Bool.and_eq_true] at h
    by_cases hnb : n < b
    · exact ⟨a, by simp, b, han, hnb, h.1⟩
    · have hex' : ∃ c ∈ rest, n < c := by
        obtain ⟨c, hc, hnc⟩ := hex
        rcases List.mem_cons.mp hc with rfl | hc
        · omega
        · exact ⟨c, hc, hnc⟩
      obtain ⟨a', ha', b', h1, h2, h3⟩ := cover P n rest b h.2 (by omega) hex'
      exact ⟨a', List.mem_cons_of_mem _ ha', b', h1, h2, h3⟩



/-- Extension of the window lemma: a prime `p > j` dividing some `m ∈ (n - i, n]`
divides both coefficients. -/
theorem big_factor {n i j m p : ℕ} (hij : i < j) (hjn : j ≤ n) (hp : p.Prime) (hjp : j < p)
    (hmn : m ≤ n) (hnm : n < m + i) (hpm : p ∣ m) :
    ∃ q : ℕ, q.Prime ∧ i ≤ q ∧ q ∣ Nat.gcd (n.choose i) (n.choose j) := by
  have hm0 : m % p = 0 := Nat.mod_eq_zero_of_dvd hpm
  have hnp : n % p = n - m := by
    have h1 : n % p = (n - m) % p := by
      conv_lhs => rw [show n = (n - m) + m by omega]
      rw [Nat.add_mod, hm0, add_zero, Nat.mod_mod]
    rw [h1, Nat.mod_eq_of_lt (by omega)]
  refine ⟨p, hp, by omega, Nat.dvd_gcd ?_ ?_⟩
  · refine dvd_choose_of_digit (e := 1) hp (by omega) one_pos ?_
    rw [pow_one, hnp, Nat.mod_eq_of_lt (by omega)]; omega
  · refine dvd_choose_of_digit (e := 1) hp hjn one_pos ?_
    rw [pow_one, hnp, Nat.mod_eq_of_lt hjp]; omega

/-! ### witeg4's midpoint inequality (copied from Erdos699.erdos_699.R1.H2.R1.H2.R1) -/

private lemma paired (J N h : ℕ) (hc : J ≤ N) :
    J*(J+h)*(2*N+h)^2 ≤ N*(N+h)*(2*J+h)^2 := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hc
  nlinarith only [Nat.zero_le (h^2*d*(2*J+d+h))]

private lemma endpoints (N k : ℕ) : N.ascFactorial (k+2) =
    N*(N+k+1)*(N+1).ascFactorial k := by
  calc N.ascFactorial (k+2) = (N+(k+1))*((N+k)*N.ascFactorial k) := by
         rw [Nat.ascFactorial_succ,Nat.ascFactorial_succ]
       _ = _ := by rw [← Nat.succ_ascFactorial N k]; ring

theorem midpoint (h : ℕ) (J N : ℕ) (hc : J ≤ N) :
    J.ascFactorial (h+1)*(2*N+h)^(h+1) ≤ N.ascFactorial (h+1)*(2*J+h)^(h+1) := by
  induction h using Nat.strong_induction_on generalizing J N with
  | h h ih =>
    rcases h with _|h
    · simp [Nat.ascFactorial_succ, mul_comm, mul_left_comm]
    rcases h with _|h
    · simpa [Nat.ascFactorial_succ, mul_assoc, mul_comm, mul_left_comm] using paired J N 1 hc
    · have inner := ih h (by omega) (J+1) (N+1) (by omega)
      rw [show 2*(N+1)+h=2*N+(h+2) by omega,show 2*(J+1)+h=2*J+(h+2) by omega] at inner
      have hp := Nat.mul_le_mul inner (paired J N (h+2) hc)
      rw [show h+1+1+1 = (h+1)+2 by omega,endpoints J (h+1),endpoints N (h+1),pow_add,pow_add]
      convert hp using 1 <;> ring

theorem midpoint_choose {n i j : ℕ} (hi : 0 < i) (hij : i ≤ j) (hjn : j ≤ n) :
    j.choose i * (2*n+1-i)^i ≤ n.choose i * (2*j+1-i)^i := by
  have hz := midpoint (i-1) (j+1-i) (n+1-i) (by omega)
  rw [show i-1+1=i by omega, show 2*(n+1-i)+(i-1)=2*n+1-i by omega,
      show 2*(j+1-i)+(i-1)=2*j+1-i by omega,
      ← Nat.add_descFactorial_eq_ascFactorial', ← Nat.add_descFactorial_eq_ascFactorial',
      show j+1-i+i-1=j by omega,show n+1-i+i-1=n by omega,
      Nat.descFactorial_eq_factorial_mul_choose,Nat.descFactorial_eq_factorial_mul_choose,
      mul_assoc,mul_assoc] at hz
  exact Nat.le_of_mul_le_mul_left hz (Nat.factorial_pos _)

/-! ### The small-prime part of the gcd -/

theorem gcd_cap {n i j : ℕ} (hij : i < j) (hjn : j ≤ n)
    (hcon : ∀ p : ℕ, p.Prime → i ≤ p → ¬ p ∣ Nat.gcd (n.choose i) (n.choose j)) :
    Nat.gcd (n.choose i) (n.choose j) ≤ 4 ^ i * n ^ (Nat.primesBelow (Nat.sqrt n + 1)).card := by
  have hin : i ≤ n := by omega
  have hn : 0 < n := by omega
  have hC : 0 < n.choose i := Nat.choose_pos hin
  set g := Nat.gcd (n.choose i) (n.choose j) with hg
  have hg0 : g ≠ 0 := (Nat.gcd_pos_of_pos_left _ hC).ne'
  set T := Nat.primesBelow i with hT
  set f : ℕ → ℕ := fun p => p * (if p ≤ Nat.sqrt n then n else 1) with hf
  have hS : g.primeFactors ⊆ T := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    refine Nat.mem_primesBelow.mpr ⟨?_, hpp⟩
    by_contra h
    exact hcon p hpp (not_lt.1 h) (Nat.dvd_of_mem_primeFactors hp)
  have hfac : ∀ p ∈ g.primeFactors, p ^ g.factorization p ≤ f p := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hv : g.factorization p ≤ (n.choose i).factorization p :=
      (Nat.factorization_le_iff_dvd hg0 hC.ne').2 (Nat.gcd_dvd_left _ _) p
    have hpow : p ^ g.factorization p ≤ n :=
      le_trans (Nat.pow_le_pow_right hpp.pos hv) (Nat.pow_factorization_choose_le hn)
    by_cases hs : p ≤ Nat.sqrt n
    · simp only [hf, if_pos hs]
      exact le_trans hpow (Nat.le_mul_of_pos_left n hpp.pos)
    · simp only [hf, if_neg hs, mul_one]
      have hlt : n < p * p := Nat.sqrt_lt.1 (not_le.1 hs)
      have hv1 : g.factorization p ≤ 1 := by
        by_contra h
        have h2 : p ^ 2 ≤ p ^ g.factorization p := Nat.pow_le_pow_right hpp.pos (by omega)
        have : p * p ≤ n := by rw [← pow_two]; exact le_trans h2 hpow
        omega
      calc p ^ g.factorization p ≤ p ^ 1 := Nat.pow_le_pow_right hpp.pos hv1
        _ = p := pow_one p
  have hf1 : ∀ p ∈ T, 1 ≤ f p := by
    intro p hp
    have hpp := (Nat.mem_primesBelow.mp hp).2
    simp only [hf]
    split_ifs
    · exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero hpp.ne_zero hn.ne')
    · simpa using hpp.one_lt.le
  have h1 : g ≤ ∏ p ∈ T, f p := by
    calc g = ∏ p ∈ g.primeFactors, p ^ g.factorization p := by
            conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hg0]
            rw [Finsupp.prod, Nat.support_factorization]
      _ ≤ ∏ p ∈ g.primeFactors, f p := Finset.prod_le_prod' hfac
      _ ≤ ∏ p ∈ T, f p := Finset.prod_le_prod_of_subset_of_one_le' hS (fun p hp _ => hf1 p hp)
  have h2 : ∏ p ∈ T, f p = (∏ p ∈ T, p) * n ^ (T.filter (· ≤ Nat.sqrt n)).card := by
    simp only [hf, Finset.prod_mul_distrib, Finset.prod_ite, Finset.prod_const, one_pow, mul_one]
  have h3 : (T.filter (· ≤ Nat.sqrt n)).card ≤ (Nat.primesBelow (Nat.sqrt n + 1)).card := by
    apply Finset.card_le_card
    intro p hp
    rw [Finset.mem_filter] at hp
    exact Nat.mem_primesBelow.mpr ⟨by omega, (Nat.mem_primesBelow.mp hp.1).2⟩
  have h4 : ∏ p ∈ T, p ≤ 4 ^ i := by
    calc ∏ p ∈ T, p ≤ primorial i := by
          unfold primorial
          apply Finset.prod_le_prod_of_subset_of_one_le'
          · intro p hp
            have := Nat.mem_primesBelow.mp hp
            rw [Finset.mem_filter, Finset.mem_range]
            exact ⟨by omega, this.2⟩
          · intro p hp _
            exact (Finset.mem_filter.mp hp).2.one_lt.le
      _ ≤ 4 ^ i := primorial_le_four_pow i
  calc g ≤ ∏ p ∈ T, f p := h1
    _ = (∏ p ∈ T, p) * n ^ (T.filter (· ≤ Nat.sqrt n)).card := h2
    _ ≤ 4 ^ i * n ^ (Nat.primesBelow (Nat.sqrt n + 1)).card :=
        Nat.mul_le_mul h4 (Nat.pow_le_pow_right hn h3)


/-! ### A wheel-30 prime count: `7 π'(x) ≤ 2 x` for `x ≥ 300` -/

theorem not_prime_of_dvd {v p : ℕ} (hp : 1 < p) (hlt : p < v) (hd : p ∣ v) : ¬ v.Prime := by
  intro hv
  rcases (Nat.dvd_prime hv).mp hd with h | h <;> omega

theorem thirty_block (m : ℕ) :
    Nat.count (fun k => (30 * (m + 1) + k).Prime) 30 ≤ 8 := by
  rw [Nat.count_eq_card_filter_range]
  calc ((Finset.range 30).filter (fun k => (30 * (m + 1) + k).Prime)).card
      ≤ ({1, 7, 11, 13, 17, 19, 23, 29} : Finset ℕ).card := by
        apply Finset.card_le_card
        intro k hk
        rw [Finset.mem_filter, Finset.mem_range] at hk
        obtain ⟨hk30, hp⟩ := hk
        interval_cases k <;> first
          | exact absurd hp (not_prime_of_dvd (p := 2) (by norm_num) (by omega) (by omega))
          | exact absurd hp (not_prime_of_dvd (p := 3) (by norm_num) (by omega) (by omega))
          | exact absurd hp (not_prime_of_dvd (p := 5) (by norm_num) (by omega) (by omega))
          | simp
    _ = 8 := by decide

theorem thirty_step (m : ℕ) :
    Nat.primeCounting' (30 * (m + 1) + 30) ≤ Nat.primeCounting' (30 * (m + 1)) + 8 := by
  unfold Nat.primeCounting'
  rw [Nat.count_add]
  have := thirty_block m
  omega

set_option maxRecDepth 100000 in
theorem pc300 : Nat.primeCounting' 300 = 62 := by decide +kernel

theorem prime_bound27 {x : ℕ} (hx : 300 ≤ x) : 7 * Nat.primeCounting' x ≤ 2 * x := by
  have base : ∀ m : ℕ, Nat.primeCounting' (30 * (m + 10)) ≤ 8 * (m + 10) - 18 := by
    intro m
    induction m with
    | zero => rw [pc300]
    | succ m ih =>
      have h := thirty_step (m + 9)
      rw [show 30 * (m + 9 + 1) + 30 = 30 * (m + 1 + 10) by ring,
        show 30 * (m + 9 + 1) = 30 * (m + 10) by ring] at h
      omega
  have h := base (x / 30 + 1 - 10)
  rw [show x / 30 + 1 - 10 + 10 = x / 30 + 1 by omega] at h
  have h' := Nat.monotone_primeCounting' (show x ≤ 30 * (x / 30 + 1) by omega)
  omega

/-- Counting with the 2/7 bound: `n^5 ≤ j^7`. -/
theorem seven_bound {n i j c : ℕ} (hn : 0 < n) (hi : 1 ≤ i) (hc : 7 * c ≤ 2 * i)
    (h : n ^ i ≤ n ^ c * j ^ i) : n ^ 5 ≤ j ^ 7 := by
  have h6 : n ^ (2 * i) * (n ^ 5) ^ i ≤ n ^ (2 * i) * (j ^ 7) ^ i :=
    calc n ^ (2 * i) * (n ^ 5) ^ i = (n ^ i) ^ 7 := by ring
      _ ≤ (n ^ c * j ^ i) ^ 7 := Nat.pow_le_pow_left h 7
      _ = n ^ (7 * c) * (j ^ 7) ^ i := by ring
      _ ≤ n ^ (2 * i) * (j ^ 7) ^ i := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hn hc)
  have h7 : (n ^ 5) ^ i ≤ (j ^ 7) ^ i := Nat.le_of_mul_le_mul_left h6 (Nat.pow_pos hn)
  exact (Nat.pow_le_pow_iff_left (by omega)).1 h7

end E699B3
end

/-! ### from B3Cap.lean -/
section
/-! Erdős 699: `gcd ≤ primorial i · n^{π(√n+1)}` and a small extension of the 2/7 prime bound
(Grok Bot). -/

namespace E699B3

theorem gcd_cap4 {n i j : ℕ} (hij : i < j) (hjn : j ≤ n)
    (hcon : ∀ p : ℕ, p.Prime → i ≤ p → ¬ p ∣ Nat.gcd (n.choose i) (n.choose j)) :
    Nat.gcd (n.choose i) (n.choose j) ≤ primorial i * n ^ (Nat.primesBelow (Nat.sqrt n + 1)).card := by
  have hin : i ≤ n := by omega
  have hn : 0 < n := by omega
  have hC : 0 < n.choose i := Nat.choose_pos hin
  set g := Nat.gcd (n.choose i) (n.choose j) with hg
  have hg0 : g ≠ 0 := (Nat.gcd_pos_of_pos_left _ hC).ne'
  set T := Nat.primesBelow i with hT
  set f : ℕ → ℕ := fun p => p * (if p ≤ Nat.sqrt n then n else 1) with hf
  have hS : g.primeFactors ⊆ T := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    refine Nat.mem_primesBelow.mpr ⟨?_, hpp⟩
    by_contra h
    exact hcon p hpp (not_lt.1 h) (Nat.dvd_of_mem_primeFactors hp)
  have hfac : ∀ p ∈ g.primeFactors, p ^ g.factorization p ≤ f p := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hv : g.factorization p ≤ (n.choose i).factorization p :=
      (Nat.factorization_le_iff_dvd hg0 hC.ne').2 (Nat.gcd_dvd_left _ _) p
    have hpow : p ^ g.factorization p ≤ n :=
      le_trans (Nat.pow_le_pow_right hpp.pos hv) (Nat.pow_factorization_choose_le hn)
    by_cases hs : p ≤ Nat.sqrt n
    · simp only [hf, if_pos hs]
      exact le_trans hpow (Nat.le_mul_of_pos_left n hpp.pos)
    · simp only [hf, if_neg hs, mul_one]
      have hlt : n < p * p := Nat.sqrt_lt.1 (not_le.1 hs)
      have hv1 : g.factorization p ≤ 1 := by
        by_contra h
        have h2 : p ^ 2 ≤ p ^ g.factorization p := Nat.pow_le_pow_right hpp.pos (by omega)
        have : p * p ≤ n := by rw [← pow_two]; exact le_trans h2 hpow
        omega
      calc p ^ g.factorization p ≤ p ^ 1 := Nat.pow_le_pow_right hpp.pos hv1
        _ = p := pow_one p
  have hf1 : ∀ p ∈ T, 1 ≤ f p := by
    intro p hp
    have hpp := (Nat.mem_primesBelow.mp hp).2
    simp only [hf]
    split_ifs
    · exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero hpp.ne_zero hn.ne')
    · simpa using hpp.one_lt.le
  have h1 : g ≤ ∏ p ∈ T, f p := by
    calc g = ∏ p ∈ g.primeFactors, p ^ g.factorization p := by
            conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hg0]
            rw [Finsupp.prod, Nat.support_factorization]
      _ ≤ ∏ p ∈ g.primeFactors, f p := Finset.prod_le_prod' hfac
      _ ≤ ∏ p ∈ T, f p := Finset.prod_le_prod_of_subset_of_one_le' hS (fun p hp _ => hf1 p hp)
  have h2 : ∏ p ∈ T, f p = (∏ p ∈ T, p) * n ^ (T.filter (· ≤ Nat.sqrt n)).card := by
    simp only [hf, Finset.prod_mul_distrib, Finset.prod_ite, Finset.prod_const, one_pow, mul_one]
  have h3 : (T.filter (· ≤ Nat.sqrt n)).card ≤ (Nat.primesBelow (Nat.sqrt n + 1)).card := by
    apply Finset.card_le_card
    intro p hp
    rw [Finset.mem_filter] at hp
    exact Nat.mem_primesBelow.mpr ⟨by omega, (Nat.mem_primesBelow.mp hp.1).2⟩
  have h4 : ∏ p ∈ T, p ≤ primorial i := by
    unfold primorial
    apply Finset.prod_le_prod_of_subset_of_one_le'
    · intro p hp
      have := Nat.mem_primesBelow.mp hp
      rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, this.2⟩
    · intro p hp _
      exact (Finset.mem_filter.mp hp).2.one_lt.le
  calc g ≤ ∏ p ∈ T, f p := h1
    _ = (∏ p ∈ T, p) * n ^ (T.filter (· ≤ Nat.sqrt n)).card := h2
    _ ≤ primorial i * n ^ (Nat.primesBelow (Nat.sqrt n + 1)).card :=
        Nat.mul_le_mul h4 (Nat.pow_le_pow_right hn h3)

theorem prime_bound27' {x : ℕ} (hx : 217 ≤ x) : 7 * Nat.primeCounting' x ≤ 2 * x := by
  by_cases h : 300 ≤ x
  · exact prime_bound27 h
  · have := Nat.monotone_primeCounting' (show x ≤ 300 by omega)
    rw [pc300] at this
    omega

end E699B3
end

/-! ### from B3Prim.lean -/
section
/-! Erdős 699, Chebyshev's upper bound `ψ(N) ≤ 1.105552 N + 5 (log N + 1)^2`
(weights 1, 2, 3, 5, 30), hence `log (primorial i) ≤ 1.105552 i + 5 (log i + 1)^2`. -/

namespace E699N3
open Real

private def W30p : List (ℕ × ℕ) := [(1, 1), (30, 1)]
private def W30n : List (ℕ × ℕ) := [(2, 1), (3, 1), (5, 1)]
private def W30 : Weights := mkW W30p W30n

theorem W30_pos : ∀ p ∈ W30, 1 ≤ p.1 := by decide +kernel
theorem W30_pos0 : ∀ p ∈ W30, 0 < p.1 := by decide +kernel
theorem W30_dvd : ∀ p ∈ W30, p.1 ∣ 30 := by decide +kernel
theorem W30_mean : fW W30 30 = 0 := by decide +kernel
theorem W30_per : ∀ k < 30, 0 ≤ fW W30 k := by decide +kernel
theorem W30_small : ∀ k < 6, 1 ≤ k → hR [(1, 6, 1)] k ≤ fW W30 k := by decide +kernel
theorem W30_B : ∀ r ∈ ([(1, 6, 1)] : Runs), r.2.1 ≤ 6 := by decide +kernel
theorem W30_R1 : ∀ r ∈ ([(1, 6, 1)] : Runs), 1 ≤ r.1 ∧ r.1 ≤ r.2.1 := by decide +kernel

theorem W30_pt : ∀ k, 1 ≤ k → hR [(1, 6, 1)] k ≤ fW W30 k :=
  upper_pt W30 [(1, 6, 1)] 30 6 (by norm_num) W30_dvd W30_mean W30_B W30_small W30_per

theorem W30_KW : KW W30 ≤ 921293 / 1000000 := by
  simp only [W30, W30p, W30n, mkW, posW, negW, List.map_cons, List.map_nil, List.cons_append,
    List.nil_append, KW]
  push_cast
  rw [Real.log_one, log_30]
  linarith [log2_lo', log2_hi', log3_lo, log3_hi, log5_lo, log5_hi]

theorem W30_abs : absW W30 = 5 := by
  rw [W30, absW_mkW]; norm_num [sumN, W30p, W30n]

theorem psi_cheb (N : ℕ) : S N ≤ (1105552 / 1000000) * N + 5 * (Real.log N + 1) ^ 2 := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [S]
  have hs := upper_struct W30 [(1, 6, 1)] W30_pos0 W30_R1 W30_pt N
  simp only [SR, Nat.div_one] at hs
  have hc := (CW_bounds W30 30 (by norm_num) W30_dvd W30_pos W30_mean N hN).2
  rw [W30_abs] at hc
  have hl0 : 0 ≤ Real.log N := Real.log_natCast_nonneg N
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hKN : KW W30 * N ≤ 921293 / 1000000 * N := mul_le_mul_of_nonneg_right W30_KW hN0
  rcases Nat.lt_or_ge N 6 with h6 | h6
  · have h0 : N / 6 = 0 := Nat.div_eq_of_lt h6
    rw [h0] at hs
    have hS0 : S 0 = 0 := by simp [S]
    rw [hS0] at hs
    push_cast at hs
    have hL : 1 ≤ Real.log N + 1 := by linarith
    nlinarith [mul_le_mul_of_nonneg_left hL (show (0:ℝ) ≤ Real.log N + 1 by linarith)]
  · have hih := ih (N / 6) (Nat.div_lt_self hN (by norm_num))
    have hq : 0 < N / 6 := Nat.div_pos h6 (by norm_num)
    have f0 : ((N / 6 : ℕ) : ℝ) ≤ (N : ℝ) / 6 := floor_le N 6
    have hq0 : (0 : ℝ) < ((N / 6 : ℕ) : ℝ) := by exact_mod_cast hq
    have hlog6 : Real.log ((N / 6 : ℕ) : ℝ) ≤ Real.log N - Real.log 6 := by
      rw [← Real.log_div (by positivity) (by norm_num)]
      exact Real.log_le_log hq0 f0
    have hl6 : 0 ≤ Real.log ((N / 6 : ℕ) : ℝ) := Real.log_natCast_nonneg _
    have hlog6v : (179 / 100 : ℝ) ≤ Real.log 6 := by rw [log_6]; linarith [log2_lo', log3_lo]
    set L := Real.log N + 1 with hLdef
    set lam6 := Real.log 6 with hlam
    have hsq : (Real.log ((N / 6 : ℕ) : ℝ) + 1) ^ 2 ≤ (L - lam6) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    have hLl : lam6 + 1 ≤ L := by linarith
    have key : 5 * L + 5 * (L - lam6) ^ 2 ≤ 5 * L ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.2 hLl) (show (0 : ℝ) ≤ 2 * lam6 - 1 by linarith)]
    have hU : (1105552 / 1000000 : ℝ) * ((N / 6 : ℕ) : ℝ) ≤ (1105552 / 1000000) * ((N : ℝ) / 6) :=
      mul_le_mul_of_nonneg_left f0 (by norm_num)
    push_cast at hs
    nlinarith

/-- `log (primorial i) ≤ 1.105552 i + 5 (log i + 1)^2`. -/
theorem log_primorial_le (i : ℕ) :
    Real.log (primorial i : ℝ) ≤ (1105552 / 1000000) * i + 5 * (Real.log i + 1) ^ 2 := by
  have h1 := Chebyshev.theta_le_psi (i : ℝ)
  rw [psi_nat, Chebyshev.theta_eq_log_primorial, Nat.floor_natCast] at h1
  exact le_trans h1 (psi_cheb i)

end E699N3
end

/-! ### from B3Tail.lean -/
section
/-! Erdős 699, band j ≤ 3i: the tail `i ≥ 8000`, `n > 12 i` (Grok Bot). -/

namespace E699B3
open Real

theorem log_le_lin (y c : ℝ) (hy : 0 < y) (hc : 0 < c) : Real.log y ≤ Real.log c + y / c - 1 := by
  have h := Real.log_le_sub_one_of_pos (div_pos hy hc)
  rw [Real.log_div hy.ne' hc.ne'] at h; linarith

theorem log5_lt : Real.log 5 < 7 / 3 * Real.log 2 := by
  have h : Real.log ((5 : ℝ) ^ 3) < Real.log ((2 : ℝ) ^ 7) :=
    Real.log_lt_log (by norm_num) (by norm_num)
  rw [Real.log_pow, Real.log_pow] at h
  push_cast at h; linarith

theorem log3_lt : Real.log 3 < 8 / 5 * Real.log 2 := by
  have h : Real.log ((3 : ℝ) ^ 5) < Real.log ((2 : ℝ) ^ 8) :=
    Real.log_lt_log (by norm_num) (by norm_num)
  rw [Real.log_pow, Real.log_pow] at h
  push_cast at h; linarith

theorem log320_le : Real.log 320 ≤ 5.7763 := by
  have h : Real.log 320 = 6 * Real.log 2 + Real.log 5 := by
    rw [show (320 : ℝ) = 2 ^ 6 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow]; push_cast; ring
  have := log5_lt
  have := Real.log_two_lt_d9
  rw [h]; nlinarith

theorem log2187_le : Real.log 2187 ≤ 7.7637 := by
  have h : Real.log 2187 = 7 * Real.log 3 := by
    rw [show (2187 : ℝ) = 3 ^ 7 by norm_num, Real.log_pow]; push_cast; ring
  have := log3_lt
  have := Real.log_two_lt_d9
  rw [h]; nlinarith

theorem tail_base (I : ℝ) (hI : 8000 ≤ I) :
    (4 / 7) * (Real.sqrt (12 * I) + 1) * Real.log (Real.sqrt (12 * I)) <
      I * Real.log ((23 * I + 1) / (20 * I + 4)) := by
  set r := Real.sqrt (12 * I) with hrdef
  have hr2 : r ^ 2 = 12 * I := Real.sq_sqrt (by linarith)
  have hr : 309 ≤ r := Real.le_sqrt_of_sq_le (by nlinarith)
  have hpos : 0 < (23 * I + 1) / (20 * I + 4) := by positivity
  have hlog := Real.one_sub_inv_le_log_of_pos hpos
  rw [inv_div] at hlog
  have h1 : (13 / 100 : ℝ) ≤ 1 - (20 * I + 4) / (23 * I + 1) := by
    rw [le_sub_iff_add_le, ← le_sub_iff_add_le', div_le_iff₀ (by positivity)]
    nlinarith
  have hlr := log_le_lin r 320 (by linarith) (by norm_num)
  have h320 := log320_le
  have hlogr : Real.log r ≤ 4.7763 + r / 320 := by linarith
  have hlr0 : 0 ≤ Real.log r := Real.log_nonneg (by linarith)
  have step1 : (4 / 7) * (r + 1) * Real.log r ≤ (4 / 7) * (r + 1) * (4.7763 + r / 320) := by
    apply mul_le_mul_of_nonneg_left hlogr; positivity
  have step2 : (4 / 7) * (r + 1) * (4.7763 + r / 320) < (13 / 100) * I := by
    nlinarith [mul_nonneg (sub_nonneg.2 hr) (sub_nonneg.2 hr)]
  have step3 : (13 / 100) * I ≤ I * Real.log ((23 * I + 1) / (20 * I + 4)) := by
    nlinarith
  linarith

theorem tail_slope (I t t0 : ℝ) (hI : 8000 ≤ I) (ht : 0 < t) (ht0 : 309 ≤ t0)
    (h10 : t ^ 10 ≤ (3 * I) ^ 7) : (4 / 7) * (Real.log t + 1 + 1 / t0) ≤ I / t := by
  set w := I / t with hw
  have hw0 : 0 < w := by positivity
  have hIw : I = w * t := by rw [hw]; field_simp
  have ht3 : t ^ 3 ≤ 2187 * w ^ 7 := by
    have : t ^ 7 * t ^ 3 ≤ t ^ 7 * (2187 * w ^ 7) := by
      calc t ^ 7 * t ^ 3 = t ^ 10 := by ring
        _ ≤ (3 * I) ^ 7 := h10
        _ = t ^ 7 * (2187 * w ^ 7) := by rw [hIw]; ring
    exact le_of_mul_le_mul_left this (by positivity)
  have hw6 : 6 ≤ w := by
    by_contra hlt
    push Not at hlt
    have hw10 : w ^ 10 < 6 ^ 10 := pow_lt_pow_left₀ hlt hw0.le (by norm_num)
    have : I ^ 3 ≤ 2187 * w ^ 10 := by
      have : t ^ 10 * I ^ 3 ≤ t ^ 10 * (2187 * w ^ 10) := by
        calc t ^ 10 * I ^ 3 ≤ (3 * I) ^ 7 * I ^ 3 := by
              apply mul_le_mul_of_nonneg_right h10; positivity
          _ = 2187 * I ^ 10 := by ring
          _ = t ^ 10 * (2187 * w ^ 10) := by rw [hIw]; ring
      exact le_of_mul_le_mul_left this (by positivity)
    have hI3 : (8000 : ℝ) ^ 3 ≤ I ^ 3 := pow_le_pow_left₀ (by norm_num) hI 3
    norm_num at hw10 hI3
    linarith
  have hlogt : 3 * Real.log t ≤ Real.log 2187 + 7 * Real.log w := by
    have h := Real.log_le_log (by positivity) ht3
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_pow] at h
    push_cast at h; linarith
  have hlw : Real.log w ≤ w / 2.718 := by
    have h := log_le_lin w (Real.exp 1) hw0 (Real.exp_pos 1)
    rw [Real.log_exp] at h
    have he : (2.718 : ℝ) ≤ Real.exp 1 := le_trans (by norm_num) Real.exp_one_gt_d9.le
    have : w / Real.exp 1 ≤ w / 2.718 := div_le_div_of_nonneg_left hw0.le (by norm_num) he
    linarith
  have h2187 := log2187_le
  have ht0' : 1 / t0 ≤ 1 / 309 := one_div_le_one_div_of_le (by norm_num) ht0
  have hlt : Real.log t ≤ (7.7637 + 7 * (w / 2.718)) / 3 := by linarith
  have hfin : (4 / 7) * (Real.log t + 1 + 1 / t0) ≤
      (4 / 7) * ((7.7637 + 7 * (w / 2.718)) / 3 + 1 + 1 / 309) := by linarith
  have : (4 / 7) * ((7.7637 + 7 * (w / 2.718)) / 3 + 1 + 1 / 309) ≤ w := by
    norm_num; linarith
  linarith

theorem tail_incr (I t t0 : ℝ) (hI : 1 ≤ I) (ht0 : 0 < t0) (htt : t0 ≤ t) (ht02 : t0 ^ 2 = 12 * I) :
    I * ((t - t0) / t) ≤ I * Real.log ((2 * t ^ 2 + 1 - I) / (23 * I + 1)) := by
  have ht : 0 < t := lt_of_lt_of_le ht0 htt
  have hden : 0 < 2 * t ^ 2 + 1 - I := by nlinarith
  have hpos : 0 < (2 * t ^ 2 + 1 - I) / (23 * I + 1) := by positivity
  have hlog := Real.one_sub_inv_le_log_of_pos hpos
  rw [inv_div] at hlog
  have key : (t - t0) / t ≤ 1 - (23 * I + 1) / (2 * t ^ 2 + 1 - I) := by
    rw [show 1 - (23 * I + 1) / (2 * t ^ 2 + 1 - I) = (2 * t ^ 2 - 24 * I) / (2 * t ^ 2 + 1 - I) by
      field_simp; ring]
    rw [div_le_div_iff₀ ht hden]
    have h1 : 0 ≤ t - t0 := by linarith
    have h2 : 2 * t ^ 2 - 24 * I = 2 * (t - t0) * (t + t0) := by nlinarith
    rw [h2]
    have h3 : 2 * t ^ 2 + 1 - I ≤ 2 * t * (t + t0) := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h3 h1]
  have := le_trans key hlog
  exact mul_le_mul_of_nonneg_left this (by linarith)

theorem tail_rhs (t t0 : ℝ) (ht0 : 0 < t0) (htt : t0 ≤ t) :
    (t + 1) * Real.log t - (t0 + 1) * Real.log t0 ≤ (t - t0) * (Real.log t + 1 + 1 / t0) := by
  have ht : 0 < t := lt_of_lt_of_le ht0 htt
  have h := log_le_lin t t0 ht ht0
  have h1 : 0 ≤ t - t0 := by linarith
  have e : (t0 + 1) * (t / t0 - 1) = (t - t0) * (1 + 1 / t0) := by field_simp
  have h2 : (t0 + 1) * (Real.log t - Real.log t0) ≤ (t0 + 1) * (t / t0 - 1) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  nlinarith

theorem key_real (I x S : ℝ) (hI : 8000 ≤ I) (hx : 12 * I < x) (h5 : x ^ 5 ≤ (3 * I) ^ 7)
    (hS0 : 0 ≤ S) (hS : S ≤ 2 * (Real.sqrt x + 1) / 7) :
    I * Real.log 4 + S * Real.log x + I * Real.log (5 * I + 1) < I * Real.log (2 * x + 1 - I) := by
  set t := Real.sqrt x with htdef
  set t0 := Real.sqrt (12 * I) with ht0def
  have hx0 : 0 ≤ x := by linarith
  have htx : t ^ 2 = x := Real.sq_sqrt hx0
  have ht02 : t0 ^ 2 = 12 * I := Real.sq_sqrt (by linarith)
  have ht0 : 309 ≤ t0 := Real.le_sqrt_of_sq_le (by nlinarith)
  have htt : t0 < t := Real.sqrt_lt_sqrt (by linarith) hx
  have ht : 0 < t := by linarith
  have h10 : t ^ 10 ≤ (3 * I) ^ 7 := by rw [show t ^ 10 = (t ^ 2) ^ 5 by ring, htx]; exact h5
  have hlogx : Real.log x = 2 * Real.log t := by rw [← htx, Real.log_pow]; push_cast; ring
  have hlt0 : 0 ≤ Real.log t := Real.log_nonneg (by linarith)
  have hSlog : S * Real.log x ≤ (4 / 7) * (t + 1) * Real.log t := by
    rw [hlogx]
    have := mul_le_mul_of_nonneg_right hS (show 0 ≤ 2 * Real.log t by linarith)
    nlinarith
  have hbase := tail_base I hI
  rw [← ht0def] at hbase
  have hinc := tail_incr I t t0 (by linarith) (by linarith) htt.le ht02
  have hslope := tail_slope I t t0 hI ht ht0 h10
  have hrhs := tail_rhs t t0 (by linarith) htt.le
  -- split the logarithm
  have hA : Real.log (2 * x + 1 - I) = Real.log 4 + Real.log (5 * I + 1) +
      Real.log ((23 * I + 1) / (20 * I + 4)) + Real.log ((2 * t ^ 2 + 1 - I) / (23 * I + 1)) := by
    rw [htx, Real.log_div (by positivity) (by positivity), Real.log_div (by nlinarith) (by positivity),
      show (20 * I + 4 : ℝ) = 4 * (5 * I + 1) by ring, Real.log_mul (by norm_num) (by positivity)]
    ring
  rw [hA]
  have hmul : (t - t0) * ((4 / 7) * (Real.log t + 1 + 1 / t0)) ≤ (t - t0) * (I / t) :=
    mul_le_mul_of_nonneg_left hslope (by linarith)
  have hIt : I * ((t - t0) / t) = (t - t0) * (I / t) := by ring
  nlinarith

theorem tail3 (n i j : ℕ) (hi : 8000 ≤ i) (hij : i < j) (hjn : j ≤ n / 2) (hc : j ≤ 3 * i)
    (hn : 12 * i < n) :
    ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j) := by
  by_contra hne
  have hcon : ∀ p : ℕ, p.Prime → i ≤ p → ¬ p ∣ Nat.gcd (n.choose i) (n.choose j) :=
    fun p hp hip hd => hne ⟨p, hp, hip, hd⟩
  obtain ⟨c, _, hcpi, hpow⟩ := counting (by omega) hij hjn hcon
  have h7c : 7 * c ≤ 2 * i := le_trans (Nat.mul_le_mul_left 7 hcpi) (prime_bound27 (by omega))
  have hn0 : 0 < n := by omega
  have h57 := seven_bound hn0 (by omega) h7c hpow
  have hj7 : j ^ 7 ≤ (3 * i) ^ 7 := Nat.pow_le_pow_left hc 7
  have hjn' : j ≤ n := le_trans hjn (Nat.div_le_self n 2)
  have hgcap := gcd_cap hij hjn' hcon
  set s := (Nat.primesBelow (Nat.sqrt n + 1)).card with hsdef
  set g := Nat.gcd (n.choose i) (n.choose j) with hg
  have hsq : 309 ≤ Nat.sqrt n := Nat.le_sqrt.2 (by omega)
  have hs7 : 7 * s ≤ 2 * (Nat.sqrt n + 1) := by
    rw [hsdef, Nat.primesBelow_card_eq_primeCounting']
    exact prime_bound27 (by omega)
  have hCj : 0 < j.choose i := Nat.choose_pos hij.le
  have hCn : 0 < n.choose i := Nat.choose_pos (by omega)
  have hA : n.choose i ≤ g * j.choose i :=
    Nat.le_of_dvd (Nat.mul_pos (Nat.gcd_pos_of_pos_left _ hCn) hCj) (choose_dvd_gcd_mul hij.le)
  have hmid := midpoint_choose (by omega : 0 < i) hij.le hjn'
  have h2j : 2 * j + 1 - i ≤ 5 * i + 1 := by omega
  have hkey : (2 * n + 1 - i) ^ i ≤ 4 ^ i * n ^ s * (5 * i + 1) ^ i := by
    have h1 : j.choose i * (2 * n + 1 - i) ^ i ≤ j.choose i * (g * (2 * j + 1 - i) ^ i) := by
      calc j.choose i * (2 * n + 1 - i) ^ i ≤ n.choose i * (2 * j + 1 - i) ^ i := hmid
        _ ≤ (g * j.choose i) * (2 * j + 1 - i) ^ i := Nat.mul_le_mul_right _ hA
        _ = j.choose i * (g * (2 * j + 1 - i) ^ i) := by ring
    have h2 := Nat.le_of_mul_le_mul_left h1 hCj
    calc (2 * n + 1 - i) ^ i ≤ g * (2 * j + 1 - i) ^ i := h2
      _ ≤ (4 ^ i * n ^ s) * (5 * i + 1) ^ i :=
          Nat.mul_le_mul hgcap (Nat.pow_le_pow_left h2j i)
  -- pass to logarithms
  have hR : ((2 * n + 1 - i : ℕ) : ℝ) ^ i ≤ (4 : ℝ) ^ i * (n : ℝ) ^ s * ((5 * i + 1 : ℕ) : ℝ) ^ i := by
    exact_mod_cast hkey
  have hcast : ((2 * n + 1 - i : ℕ) : ℝ) = 2 * (n : ℝ) + 1 - i := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [hcast] at hR
  push_cast at hR
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
  have hpos1 : (0 : ℝ) < 2 * (n : ℝ) + 1 - i := by
    have : (i : ℝ) < n := by exact_mod_cast (show i < n by omega)
    linarith
  have hlog := Real.log_le_log (by positivity) hR
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow] at hlog
  have hiR : (8000 : ℝ) ≤ i := by exact_mod_cast hi
  have hxR : 12 * (i : ℝ) < n := by exact_mod_cast hn
  have h5R : (n : ℝ) ^ 5 ≤ (3 * (i : ℝ)) ^ 7 := by exact_mod_cast le_trans h57 hj7
  have hS : (s : ℝ) ≤ 2 * (Real.sqrt n + 1) / 7 := by
    have h1 : (7 : ℝ) * s ≤ 2 * ((Nat.sqrt n : ℝ) + 1) := by exact_mod_cast hs7
    have h2 : (Nat.sqrt n : ℝ) ≤ Real.sqrt n := Real.nat_sqrt_le_real_sqrt
    linarith
  have := key_real i n s hiR hxR h5R (Nat.cast_nonneg _) hS
  linarith

end E699B3
end

/-! ### from B3Tail10.lean -/
section
/-! Erdős 699, band j ≤ 3i: the tail `i ≥ 8000`, `n > 10 i`, with Chebyshev's bound for the
primorial (Grok Bot). -/

namespace E699B3
open Real

theorem log256_le : Real.log 256 ≤ 5.5452 := by
  have h : Real.log 256 = 8 * Real.log 2 := by
    rw [show (256 : ℝ) = 2 ^ 8 by norm_num, Real.log_pow]; push_cast; ring
  rw [h]; linarith [E699N3.log2_hi']

theorem log10_ge : 2.3025 ≤ Real.log 10 := by
  rw [E699N3.log_10]; linarith [E699N3.log2_lo', E699N3.log5_lo]

theorem log_ratio10_ge : 1.3217 ≤ Real.log (15 / 4) := by
  have h : Real.log (15 / 4) = Real.log 3 + Real.log 5 - 2 * Real.log 2 := by
    rw [show (15 / 4 : ℝ) = 3 * 5 / 2 ^ 2 by norm_num, Real.log_div (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num), Real.log_pow]; push_cast; ring
  rw [h]; linarith [E699N3.log2_hi', E699N3.log3_lo, E699N3.log5_lo]

theorem tail_base10 (I : ℝ) (hI : 8000 ≤ I) :
    (4 / 7) * (Real.sqrt (10 * I) + 1) * Real.log (Real.sqrt (10 * I)) +
      5 * (Real.log I + 1) ^ 2 + (1105552 / 1000000) * I <
      I * Real.log ((19 * I + 1) / (5 * I + 1)) := by
  set r := Real.sqrt (10 * I) with hrdef
  have hr2 : r ^ 2 = 10 * I := Real.sq_sqrt (by linarith)
  have hr : 282 ≤ r := Real.le_sqrt_of_sq_le (by nlinarith)
  have hrat : Real.log (15 / 4) ≤ Real.log ((19 * I + 1) / (5 * I + 1)) := by
    apply Real.log_le_log (by norm_num)
    rw [le_div_iff₀ (by positivity)]; nlinarith
  have hq := log_ratio10_ge
  have hlr := log_le_lin r 256 (by linarith) (by norm_num)
  have h256 := log256_le
  have hlogr : Real.log r ≤ 4.5452 + r / 256 := by linarith
  have hlr0 : 0 ≤ Real.log r := Real.log_nonneg (by linarith)
  have hI0 : 0 < I := by linarith
  have hlogI : Real.log I = 2 * Real.log r - Real.log 10 := by
    have : I = r ^ 2 / 10 := by rw [hr2]; ring
    rw [this, Real.log_div (by positivity) (by norm_num), Real.log_pow]; push_cast; ring
  have h10 := log10_ge
  have hlI0 : 0 ≤ Real.log I + 1 := by have := Real.log_nonneg (show (1:ℝ) ≤ I by linarith); linarith
  have hsq : (Real.log I + 1) ^ 2 ≤ (7.7879 + r / 128) ^ 2 := by
    apply pow_le_pow_left₀ hlI0
    rw [hlogI]; linarith
  have step1 : (4 / 7) * (r + 1) * Real.log r ≤ (4 / 7) * (r + 1) * (4.5452 + r / 256) := by
    apply mul_le_mul_of_nonneg_left hlogr; positivity
  have step3 : I * 1.3217 ≤ I * Real.log ((19 * I + 1) / (5 * I + 1)) := by
    apply mul_le_mul_of_nonneg_left (by linarith) hI0.le
  nlinarith [mul_nonneg (sub_nonneg.2 hr) (sub_nonneg.2 hr), mul_nonneg (sub_nonneg.2 hr) (show (0:ℝ) ≤ r by linarith)]

theorem tail_slope10 (I t t0 : ℝ) (hI : 8000 ≤ I) (ht : 0 < t) (ht0 : 282 ≤ t0)
    (h10 : t ^ 10 ≤ (3 * I) ^ 7) : (4 / 7) * (Real.log t + 1 + 1 / t0) ≤ I / t := by
  have h := tail_slope I t 309 hI ht le_rfl h10
  have : 1 / t0 ≤ 1 / 282 := one_div_le_one_div_of_le (by norm_num) ht0
  -- the bound with t0 = 309 has slack; redo the last step
  set w := I / t with hw
  have hw0 : 0 < w := by positivity
  have hIw : I = w * t := by rw [hw]; field_simp
  have ht3 : t ^ 3 ≤ 2187 * w ^ 7 := by
    have : t ^ 7 * t ^ 3 ≤ t ^ 7 * (2187 * w ^ 7) := by
      calc t ^ 7 * t ^ 3 = t ^ 10 := by ring
        _ ≤ (3 * I) ^ 7 := h10
        _ = t ^ 7 * (2187 * w ^ 7) := by rw [hIw]; ring
    exact le_of_mul_le_mul_left this (by positivity)
  have hw6 : 6 ≤ w := by
    by_contra hlt
    push Not at hlt
    have hw10 : w ^ 10 < 6 ^ 10 := pow_lt_pow_left₀ hlt hw0.le (by norm_num)
    have : I ^ 3 ≤ 2187 * w ^ 10 := by
      have : t ^ 10 * I ^ 3 ≤ t ^ 10 * (2187 * w ^ 10) := by
        calc t ^ 10 * I ^ 3 ≤ (3 * I) ^ 7 * I ^ 3 := by
              apply mul_le_mul_of_nonneg_right h10; positivity
          _ = 2187 * I ^ 10 := by ring
          _ = t ^ 10 * (2187 * w ^ 10) := by rw [hIw]; ring
      exact le_of_mul_le_mul_left this (by positivity)
    have hI3 : (8000 : ℝ) ^ 3 ≤ I ^ 3 := pow_le_pow_left₀ (by norm_num) hI 3
    norm_num at hw10 hI3
    linarith
  have hlogt : 3 * Real.log t ≤ Real.log 2187 + 7 * Real.log w := by
    have h := Real.log_le_log (by positivity) ht3
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_pow] at h
    push_cast at h; linarith
  have hlw : Real.log w ≤ w / 2.718 := by
    have h := log_le_lin w (Real.exp 1) hw0 (Real.exp_pos 1)
    rw [Real.log_exp] at h
    have he : (2.718 : ℝ) ≤ Real.exp 1 := le_trans (by norm_num) Real.exp_one_gt_d9.le
    have : w / Real.exp 1 ≤ w / 2.718 := div_le_div_of_nonneg_left hw0.le (by norm_num) he
    linarith
  have h2187 := log2187_le
  have hlt : Real.log t ≤ (7.7637 + 7 * (w / 2.718)) / 3 := by linarith
  have hfin : (4 / 7) * (Real.log t + 1 + 1 / t0) ≤
      (4 / 7) * ((7.7637 + 7 * (w / 2.718)) / 3 + 1 + 1 / 282) := by linarith
  have : (4 / 7) * ((7.7637 + 7 * (w / 2.718)) / 3 + 1 + 1 / 282) ≤ w := by
    norm_num; linarith
  linarith

theorem tail_incr10 (I t t0 : ℝ) (hI : 1 ≤ I) (ht0 : 0 < t0) (htt : t0 ≤ t) (ht02 : t0 ^ 2 = 10 * I) :
    I * ((t - t0) / t) ≤ I * Real.log ((2 * t ^ 2 + 1 - I) / (19 * I + 1)) := by
  have ht : 0 < t := lt_of_lt_of_le ht0 htt
  have hden : 0 < 2 * t ^ 2 + 1 - I := by nlinarith
  have hpos : 0 < (2 * t ^ 2 + 1 - I) / (19 * I + 1) := by positivity
  have hlog := Real.one_sub_inv_le_log_of_pos hpos
  rw [inv_div] at hlog
  have key : (t - t0) / t ≤ 1 - (19 * I + 1) / (2 * t ^ 2 + 1 - I) := by
    rw [show 1 - (19 * I + 1) / (2 * t ^ 2 + 1 - I) = (2 * t ^ 2 - 20 * I) / (2 * t ^ 2 + 1 - I) by
      field_simp; ring]
    rw [div_le_div_iff₀ ht hden]
    have h1 : 0 ≤ t - t0 := by linarith
    have h2 : 2 * t ^ 2 - 20 * I = 2 * (t - t0) * (t + t0) := by nlinarith
    rw [h2]
    have h3 : 2 * t ^ 2 + 1 - I ≤ 2 * t * (t + t0) := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h3 h1]
  have := le_trans key hlog
  exact mul_le_mul_of_nonneg_left this (by linarith)

theorem key_real10 (I x S Lp : ℝ) (hI : 8000 ≤ I) (hx : 10 * I < x) (h5 : x ^ 5 ≤ (3 * I) ^ 7)
    (hS0 : 0 ≤ S) (hS : S ≤ 2 * (Real.sqrt x + 1) / 7)
    (hP : Lp ≤ (1105552 / 1000000) * I + 5 * (Real.log I + 1) ^ 2) :
    Lp + S * Real.log x + I * Real.log (5 * I + 1) < I * Real.log (2 * x + 1 - I) := by
  set t := Real.sqrt x with htdef
  set t0 := Real.sqrt (10 * I) with ht0def
  have hx0 : 0 ≤ x := by linarith
  have htx : t ^ 2 = x := Real.sq_sqrt hx0
  have ht02 : t0 ^ 2 = 10 * I := Real.sq_sqrt (by linarith)
  have ht0 : 282 ≤ t0 := Real.le_sqrt_of_sq_le (by nlinarith)
  have htt : t0 < t := Real.sqrt_lt_sqrt (by linarith) hx
  have ht : 0 < t := by linarith
  have h10 : t ^ 10 ≤ (3 * I) ^ 7 := by rw [show t ^ 10 = (t ^ 2) ^ 5 by ring, htx]; exact h5
  have hlogx : Real.log x = 2 * Real.log t := by rw [← htx, Real.log_pow]; push_cast; ring
  have hlt0 : 0 ≤ Real.log t := Real.log_nonneg (by linarith)
  have hSlog : S * Real.log x ≤ (4 / 7) * (t + 1) * Real.log t := by
    rw [hlogx]
    have := mul_le_mul_of_nonneg_right hS (show 0 ≤ 2 * Real.log t by linarith)
    nlinarith
  have hbase := tail_base10 I hI
  rw [← ht0def] at hbase
  have hinc := tail_incr10 I t t0 (by linarith) (by linarith) htt.le ht02
  have hslope := tail_slope10 I t t0 hI ht ht0 h10
  have hrhs := tail_rhs t t0 (by linarith) htt.le
  have hA : Real.log (2 * x + 1 - I) = Real.log (5 * I + 1) +
      Real.log ((19 * I + 1) / (5 * I + 1)) + Real.log ((2 * t ^ 2 + 1 - I) / (19 * I + 1)) := by
    rw [htx, Real.log_div (by positivity) (by positivity), Real.log_div (by nlinarith) (by positivity)]
    ring
  rw [hA]
  have hmul : (t - t0) * ((4 / 7) * (Real.log t + 1 + 1 / t0)) ≤ (t - t0) * (I / t) :=
    mul_le_mul_of_nonneg_left hslope (by linarith)
  have hIt : I * ((t - t0) / t) = (t - t0) * (I / t) := by ring
  nlinarith

theorem tail3c (n i j : ℕ) (hi : 8000 ≤ i) (hij : i < j) (hjn : j ≤ n / 2) (hc : j ≤ 3 * i)
    (hn : 10 * i < n) :
    ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j) := by
  by_contra hne
  have hcon : ∀ p : ℕ, p.Prime → i ≤ p → ¬ p ∣ Nat.gcd (n.choose i) (n.choose j) :=
    fun p hp hip hd => hne ⟨p, hp, hip, hd⟩
  obtain ⟨c, _, hcpi, hpow⟩ := counting (by omega) hij hjn hcon
  have h7c : 7 * c ≤ 2 * i := le_trans (Nat.mul_le_mul_left 7 hcpi) (prime_bound27 (by omega))
  have hn0 : 0 < n := by omega
  have h57 := seven_bound hn0 (by omega) h7c hpow
  have hj7 : j ^ 7 ≤ (3 * i) ^ 7 := Nat.pow_le_pow_left hc 7
  have hjn' : j ≤ n := le_trans hjn (Nat.div_le_self n 2)
  have hgcap := gcd_cap4 hij hjn' hcon
  set s := (Nat.primesBelow (Nat.sqrt n + 1)).card with hsdef
  set g := Nat.gcd (n.choose i) (n.choose j) with hg
  have hsq : 282 ≤ Nat.sqrt n := Nat.le_sqrt.2 (by omega)
  have hs7 : 7 * s ≤ 2 * (Nat.sqrt n + 1) := by
    rw [hsdef, Nat.primesBelow_card_eq_primeCounting']
    exact prime_bound27' (by omega)
  have hCj : 0 < j.choose i := Nat.choose_pos hij.le
  have hCn : 0 < n.choose i := Nat.choose_pos (by omega)
  have hA : n.choose i ≤ g * j.choose i :=
    Nat.le_of_dvd (Nat.mul_pos (Nat.gcd_pos_of_pos_left _ hCn) hCj) (choose_dvd_gcd_mul hij.le)
  have hmid := midpoint_choose (by omega : 0 < i) hij.le hjn'
  have h2j : 2 * j + 1 - i ≤ 5 * i + 1 := by omega
  have hkey : (2 * n + 1 - i) ^ i ≤ primorial i * n ^ s * (5 * i + 1) ^ i := by
    have h1 : j.choose i * (2 * n + 1 - i) ^ i ≤ j.choose i * (g * (2 * j + 1 - i) ^ i) := by
      calc j.choose i * (2 * n + 1 - i) ^ i ≤ n.choose i * (2 * j + 1 - i) ^ i := hmid
        _ ≤ (g * j.choose i) * (2 * j + 1 - i) ^ i := Nat.mul_le_mul_right _ hA
        _ = j.choose i * (g * (2 * j + 1 - i) ^ i) := by ring
    have h2 := Nat.le_of_mul_le_mul_left h1 hCj
    calc (2 * n + 1 - i) ^ i ≤ g * (2 * j + 1 - i) ^ i := h2
      _ ≤ (primorial i * n ^ s) * (5 * i + 1) ^ i :=
          Nat.mul_le_mul hgcap (Nat.pow_le_pow_left h2j i)
  have hR : ((2 * n + 1 - i : ℕ) : ℝ) ^ i ≤ (primorial i : ℝ) * (n : ℝ) ^ s * ((5 * i + 1 : ℕ) : ℝ) ^ i := by
    exact_mod_cast hkey
  have hcast : ((2 * n + 1 - i : ℕ) : ℝ) = 2 * (n : ℝ) + 1 - i := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [hcast] at hR
  push_cast at hR
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
  have hpos1 : (0 : ℝ) < 2 * (n : ℝ) + 1 - i := by
    have : (i : ℝ) < n := by exact_mod_cast (show i < n by omega)
    linarith
  have hprim : (0 : ℝ) < (primorial i : ℝ) := by exact_mod_cast primorial_pos i
  have hlog := Real.log_le_log (by positivity) hR
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow, Real.log_pow] at hlog
  have hiR : (8000 : ℝ) ≤ i := by exact_mod_cast hi
  have hxR : 10 * (i : ℝ) < n := by exact_mod_cast hn
  have h5R : (n : ℝ) ^ 5 ≤ (3 * (i : ℝ)) ^ 7 := by exact_mod_cast le_trans h57 hj7
  have hS : (s : ℝ) ≤ 2 * (Real.sqrt n + 1) / 7 := by
    have h1 : (7 : ℝ) * s ≤ 2 * ((Nat.sqrt n : ℝ) + 1) := by exact_mod_cast hs7
    have h2 : (Nat.sqrt n : ℝ) ≤ Real.sqrt n := Real.nat_sqrt_le_real_sqrt
    linarith
  have := key_real10 i n s _ hiR hxR h5R (Nat.cast_nonneg _) hS (E699N3.log_primorial_le i)
  linarith

end E699B3
end

/-! ### from B3Fin.lean -/
section
/-! Erdős 699, band j ≤ 3i: the finite part `i < 8000` (Grok Bot). -/

namespace E699B3

/-- Chain condition for the band `j ≤ 3i`, with `g = b - a - 1`. -/
private def gapOK3 (a b : ℕ) : Bool :=
  decide (b - a - 1 ≤ 32) ||
  (decide (a ≤ 27000) && decide (27 * (b - a - 1) ^ 3 < a ^ 2) && decide (2187 * (b - a - 1) ^ 7 < a ^ 5)) ||
  (decide (27000 < a) && decide (2187 * (b - a - 1) ^ 7 < a ^ 5))

/-- `π'(i)` for `i ≤ 32`. -/
private def pcT : List ℕ := [0, 0, 0, 1, 2, 2, 3, 3, 4, 4, 4, 4, 5, 5, 6, 6, 6, 6, 7, 7, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 10, 10, 11]

set_option maxRecDepth 100000 in
theorem pcT_ok : ∀ i < 33, pcT.getD i 0 = Nat.primeCounting' i := by decide +kernel

/-- Witness primes. -/
private def W37 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37]

theorem W37_prime : ∀ p ∈ W37, p.Prime := by
  simp only [W37, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  norm_num

/-- Table condition for `i ≤ 32`, `i < j ≤ 3i`, `n ≤ j²`, `n^(i - π'(i)) ≤ j^i`. -/
private def tableOK3 (a b : ℕ) : Bool :=
  decide (9216 < a) || (List.range (b - a)).all fun d => (List.range (min (d + 1) 33)).all fun i =>
    (List.range' (Nat.sqrt (a + d)) (3 * i + 1 - Nat.sqrt (a + d))).all fun j =>
      !(decide (1 ≤ i) && decide (i < j) && decide (j ≤ (a + d) / 2) &&
        decide (a + d ≤ j ^ 2) && decide ((a + d) ^ (i - pcT.getD i 0) ≤ j ^ i)) ||
        witnessB W37 (a + d) i j

theorem tableOK3_sound {a b n i j : ℕ} (h : tableOK3 a b = true) (han : a ≤ n)
    (hnb : n < b) (hi : 1 ≤ i) (hi32 : i ≤ 32) (ha : a ≤ 9216) (hia : a + i ≤ n) (hij : i < j)
    (hj3 : j ≤ 3 * i) (hjn : j ≤ n / 2) (hsq : n ≤ j ^ 2)
    (hpc : n ^ (i - Nat.primeCounting' i) ≤ j ^ i) : witnessB W37 n i j = true := by
  simp only [tableOK3, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    List.mem_range'_1] at h
  rcases h with h | h
  · omega
  have hs : Nat.sqrt n ≤ j :=
    calc Nat.sqrt n ≤ Nat.sqrt (j ^ 2) := Nat.sqrt_le_sqrt hsq
      _ = j := Nat.sqrt_eq' j
  have := h (n - a) (by omega) i (by omega) j (by rw [show a + (n - a) = n by omega]; omega)
  rw [show a + (n - a) = n by omega, pcT_ok i (by omega)] at this
  simpa [hi, hij, hjn, hsq, hpc] using this

private def D0 : List ℕ := [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547]

theorem D0_ok : D0.all E699Luc.primeB = true := by decide +kernel

theorem D0_prime : ∀ p ∈ D0, p.Prime :=
  fun p hp => E699Luc.primeB_sound (List.all_eq_true.1 D0_ok p hp)

private def D1 : List ℕ := [557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229]

theorem D1_ok : D1.all E699Luc.primeB = true := by decide +kernel

theorem D1_prime : ∀ p ∈ D1, p.Prime :=
  fun p hp => E699Luc.primeB_sound (List.all_eq_true.1 D1_ok p hp)

private def D2 : List ℕ := [1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993]

theorem D2_ok : D2.all E699Luc.primeB = true := by decide +kernel

theorem D2_prime : ∀ p ∈ D2, p.Prime :=
  fun p hp => E699Luc.primeB_sound (List.all_eq_true.1 D2_ok p hp)

private def D3 : List ℕ := [1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129, 2131, 2137, 2141, 2143, 2153, 2161, 2179, 2203, 2207, 2213, 2221, 2237, 2239, 2243, 2251, 2267, 2269, 2273, 2281, 2287, 2293, 2297, 2309, 2311, 2333, 2339, 2341, 2347, 2351, 2357, 2371, 2377, 2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423, 2437, 2441, 2447, 2459, 2467, 2473, 2477, 2503, 2521, 2531, 2539, 2543, 2549, 2551, 2557, 2579, 2591, 2593, 2609, 2617, 2621, 2633, 2647, 2657, 2659, 2663, 2671, 2677, 2683, 2687, 2689, 2693, 2699, 2707, 2711, 2713, 2719, 2729, 2731, 2741, 2749]

theorem D3_ok : D3.all E699Luc.primeB = true := by decide +kernel

theorem D3_prime : ∀ p ∈ D3, p.Prime :=
  fun p hp => E699Luc.primeB_sound (List.all_eq_true.1 D3_ok p hp)

private def D4 : List ℕ := [2753, 2767, 2777, 2789, 2791, 2797, 2801, 2803, 2819, 2833, 2837, 2843, 2851, 2857, 2861, 2879, 2887, 2897, 2903, 2909, 2917, 2927, 2939, 2953, 2957, 2963, 2969, 2971, 2999, 3001, 3011, 3019, 3023, 3037, 3041, 3049, 3061, 3067, 3079, 3083, 3089, 3109, 3119, 3121, 3137, 3163, 3167, 3169, 3181, 3187, 3191, 3203, 3209, 3217, 3221, 3229, 3251, 3253, 3257, 3259, 3271, 3299, 3301, 3307, 3313, 3319, 3323, 3329, 3331, 3343, 3347, 3359, 3361, 3371, 3373, 3389, 3391, 3407, 3413, 3433, 3449, 3457, 3461, 3463, 3467, 3469, 3491, 3499, 3511, 3517, 3527, 3529, 3533, 3539, 3541, 3547, 3557, 3559, 3571, 3581]

theorem D4_ok : D4.all E699Luc.primeB = true := by decide +kernel

theorem D4_prime : ∀ p ∈ D4, p.Prime :=
  fun p hp => E699Luc.primeB_sound (List.all_eq_true.1 D4_ok p hp)

private def D5 : List ℕ := [3583, 3593, 3607, 3613, 3617, 3623, 3631, 3637, 3643, 3659, 3671, 3673, 3677, 3691, 3697, 3701, 3709, 3719, 3727, 3733, 3739, 3761, 3767, 3769, 3779, 3793, 3797, 3803, 3821, 3823, 3833, 3847, 3851, 3853, 3863, 3877, 3881, 3889, 3907, 3911, 3917, 3919, 3923, 3929, 3931, 3943, 3947, 3967, 3989, 4001, 4003, 4007, 4013, 4019, 4021, 4027, 4049, 4051, 4057, 4073, 4079, 4091, 4093, 4099, 4111, 4127, 4129, 4133, 4139, 4153, 4157, 4159, 4177, 4201, 4211, 4217, 4219, 4229, 4231, 4241, 4243, 4253, 4259, 4261, 4271, 4273, 4283, 4289, 4297, 4327, 4337, 4339, 4349, 4357, 4363, 4373, 4391, 4397, 4409, 4421]

theorem D5_ok : D5.all E699Luc.primeB = true := by decide +kernel

theorem D5_prime : ∀ p ∈ D5, p.Prime :=
  fun p hp => E699Luc.primeB_sound (List.all_eq_true.1 D5_ok p hp)

private def D6 : List ℕ := [4423, 4441, 4447, 4451, 4457, 4463, 4481, 4483, 4493, 4507, 4513, 4517, 4519, 4523, 4547, 4549, 4561, 4567, 4583, 4591, 4597, 4603, 4621, 4637, 4639, 4643, 4649, 4651, 4657, 4663, 4673, 4679, 4691, 4703, 4721, 4723, 4729, 4733, 4751, 4759, 4783, 4787, 4789, 4793, 4799, 4801, 4813, 4817, 4831, 4861, 4871, 4877, 4889, 4903, 4909, 4919, 4931, 4933, 4937, 4943, 4951, 4957, 4967, 4969, 4973, 4987, 4993, 4999, 5003, 5009, 5011, 5021, 5023, 5039, 5051, 5059, 5077, 5081, 5087, 5099, 5101, 5107, 5113, 5119, 5147, 5153, 5167, 5171, 5179, 5189, 5197, 5209, 5227, 5231, 5233, 5237, 5261, 5273, 5279, 5281]

theorem D6_ok : D6.all E699Luc.primeB = true := by decide +kernel

theorem D6_prime : ∀ p ∈ D6, p.Prime :=
  fun p hp => E699Luc.primeB_sound (List.all_eq_true.1 D6_ok p hp)

private def D7 : List ℕ := [5297, 5303, 5309, 5323, 5333, 5347, 5351, 5381, 5387, 5393, 5399, 5407, 5413, 5417, 5419, 5431, 5437, 5441, 5443, 5449, 5471, 5477, 5479, 5483, 5501, 5503, 5507, 5519, 5521, 5527, 5531, 5557, 5563, 5569, 5573, 5581, 5591, 5623, 5639, 5641, 5647, 5651, 5653, 5657, 5659, 5669, 5683, 5689, 5693, 5701, 5711, 5717, 5737, 5741, 5743, 5749, 5779, 5783, 5791, 5801, 5807, 5813, 5821, 5827, 5839, 5843, 5849, 5851, 5857, 5861, 5867, 5869, 5879, 5881, 5897, 5903, 5923, 5927, 5939, 5953, 5981, 5987, 6007, 6011, 6029, 6037, 6043, 6047, 6053, 6067, 6073, 6079, 6089, 6091, 6101, 6113, 6121, 6131, 6133, 6143]

theorem D7_ok : D7.all E699Luc.primeB = true := by decide +kernel

theorem D7_prime : ∀ p ∈ D7, p.Prime :=
  fun p hp => E699Luc.primeB_sound (List.all_eq_true.1 D7_ok p hp)

private def D8 : List ℕ := [6151, 6163, 6173, 6197, 6199, 6203, 6211, 6217, 6221, 6229, 6247, 6257, 6263, 6269, 6271, 6277, 6287, 6299, 6301, 6311, 6317, 6323, 6329, 6337, 6343, 6353, 6359, 6361, 6367, 6373, 6379, 6389, 6397, 6421, 6427, 6449, 6451, 6469, 6473, 6481, 6491, 6521, 6529, 6547, 6551, 6553, 6563, 6569, 6571, 6577, 6581, 6599, 6607, 6619, 6637, 6653, 6659, 6661, 6673, 6679, 6689, 6691, 6701, 6703, 6709, 6719, 6733, 6737, 6761, 6763, 6779, 6781, 6791, 6793, 6803, 6823, 6827, 6829, 6833, 6841, 6857, 6863, 6869, 6871, 6883, 6899, 6907, 6911, 6917, 6947, 6949, 6959, 6961, 6967, 6971, 6977, 6983, 6991, 6997, 7001]

theorem D8_ok : D8.all E699Luc.primeB = true := by decide +kernel

theorem D8_prime : ∀ p ∈ D8, p.Prime :=
  fun p hp => E699Luc.primeB_sound (List.all_eq_true.1 D8_ok p hp)

private def D9 : List ℕ := [7013, 7019, 7027, 7039, 7043, 7057, 7069, 7079, 7103, 7109, 7121, 7127, 7129, 7151, 7159, 7177, 7187, 7193, 7207, 7211, 7213, 7219, 7229, 7237, 7243, 7247, 7253, 7283, 7297, 7307, 7309, 7321, 7331, 7333, 7349, 7351, 7369, 7393, 7411, 7417, 7433, 7451, 7457, 7459, 7477, 7481, 7487, 7489, 7499, 7507, 7517, 7523, 7529, 7537, 7541, 7547, 7549, 7559, 7561, 7573, 7577, 7583, 7589, 7591, 7603, 7607, 7621, 7639, 7643, 7649, 7669, 7673, 7681, 7687, 7691, 7699, 7703, 7717, 7723, 7727, 7741, 7753, 7757, 7759, 7789, 7793, 7817, 7823, 7829, 7841, 7853, 7867, 7873, 7877, 7879, 7883, 7901, 7907, 7919, 7927]

theorem D9_ok : D9.all E699Luc.primeB = true := by decide +kernel

theorem D9_prime : ∀ p ∈ D9, p.Prime :=
  fun p hp => E699Luc.primeB_sound (List.all_eq_true.1 D9_ok p hp)

private def D10 : List ℕ := [7933, 7937, 7949, 7951, 7963, 7993, 8009, 8011, 8017, 8039, 8053, 8059, 8069, 8081, 8087, 8089, 8093, 8101, 8111, 8117, 8123, 8147, 8161, 8167, 8171, 8179, 8191, 8209, 8219, 8221, 8231, 8233, 8237, 8243, 8263, 8269, 8273, 8287, 8291, 8293, 8297, 8311, 8317, 8329, 8353, 8363, 8369, 8377, 8387, 8389, 8419, 8423, 8429, 8431, 8443, 8447, 8461, 8467, 8501, 8513, 8521, 8527, 8537, 8539, 8543, 8563, 8573, 8581, 8597, 8599, 8609, 8623, 8627, 8629, 8641, 8647, 8663, 8669, 8677, 8681, 8689, 8693, 8699, 8707, 8713, 8719, 8731, 8737, 8741, 8747, 8753, 8761, 8779, 8783, 8803, 8807, 8819, 8821, 8831, 8837]

theorem D10_ok : D10.all E699Luc.primeB = true := by decide +kernel

theorem D10_prime : ∀ p ∈ D10, p.Prime :=
  fun p hp => E699Luc.primeB_sound (List.all_eq_true.1 D10_ok p hp)

private def D11 : List ℕ := [8839, 8849, 8861, 8863, 8867, 8887, 8893, 8923, 8929, 8933, 8941, 8951, 8963, 8969, 8971, 8999, 9001, 9007, 9011, 9013, 9029, 9041, 9043, 9049, 9059, 9067, 9091, 9103, 9109, 9127, 9133, 9137, 9151, 9157, 9161, 9173, 9181, 9187, 9199, 9203, 9209, 9221, 9227, 9239, 9241, 9257, 9277, 9281, 9283, 9293, 9439, 9587, 9733, 9883, 10037, 10193, 10343, 10501, 10657, 10799, 10957, 11119, 11279, 11447, 11617, 11783, 11953, 12119, 12289, 12457, 12637, 12809, 12983, 13163, 13339, 13523, 13711, 13901, 14087, 14281, 14461, 14657, 14851, 15053, 15241, 15443, 15649, 15823, 16033, 16231, 16433, 16649, 16843, 17053, 17257, 17477, 17683, 17909, 18133, 18353]

theorem D11_ok : D11.all E699Luc.primeB = true := by decide +kernel

theorem D11_prime : ∀ p ∈ D11, p.Prime :=
  fun p hp => E699Luc.primeB_sound (List.all_eq_true.1 D11_ok p hp)

private def D12 : List ℕ := [18583, 18803, 19037, 19273, 19507, 19739, 19979, 20219, 20443, 20693, 20939, 21193, 21433, 21683, 21943, 22193, 22453, 22717, 22973, 23227, 23497, 23767, 24043, 24317, 24593, 24859, 25127, 25411, 25693, 25981, 26267, 26561, 26849, 27143, 27631, 28123, 28621, 29129, 29641, 30161, 30689, 31223, 31751, 32299, 32843, 33403, 33967, 34537, 35117, 35677, 36269, 36871, 37463, 38069, 38693, 39323, 39953, 40597, 41243, 41903, 42571, 43237, 43913, 44587, 45281, 45979, 46691, 47407, 48131, 48869, 49613, 50363, 51109, 51871, 52639, 53419, 54193, 54983, 55793, 56611, 57427, 58243, 59083, 59929, 60779, 61643, 62507, 63391, 64283, 65183, 66089, 67003, 67933, 68863, 69809, 70769, 71719, 72689, 73679, 74653]

theorem D12_ok : D12.all E699Luc.primeB = true := by decide +kernel

theorem D12_prime : ∀ p ∈ D12, p.Prime :=
  fun p hp => E699Luc.primeB_sound (List.all_eq_true.1 D12_ok p hp)

private def D13 : List ℕ := [75659, 76673, 77699, 78737, 79777, 80833, 81901, 82963, 84047, 85133, 86239, 87337, 88463, 89599, 90731, 91873, 93001, 94169, 95339, 96527, 97729, 98947, 100169, 101411, 102667, 103919, 105173, 106453, 107747, 109049, 110359, 111667, 113011, 114343, 115693, 117071, 118457, 119851, 121259, 122663, 124097, 125539, 126989, 128461, 129937, 131431, 132929, 134443, 135979, 137519, 139079, 140639, 142223, 143821, 145423, 147047, 148669, 150301, 151939, 153611, 155299, 156979, 158663, 160387, 162119, 163871, 165617, 167393, 169181, 170971, 172787, 174617, 176467, 178327, 180181, 182059, 183959, 185873, 187793, 189733, 191693, 193663, 195599, 197599, 199621, 201653, 203669, 205721, 207799, 209887, 211997, 214091, 216217, 218371, 220537, 222713, 224911, 227113, 229343, 231589]

theorem D13_ok : D13.all E699Luc.primeB = true := by decide +kernel

theorem D13_prime : ∀ p ∈ D13, p.Prime :=
  fun p hp => E699Luc.primeB_sound (List.all_eq_true.1 D13_ok p hp)

private def D14 : List ℕ := [233851, 236129, 238423, 240733, 243031, 245339, 247697, 250073, 252463, 254869, 257293, 259733, 262187, 264659, 267143, 269641, 272141, 274679, 277231, 279779, 282349, 284957, 287579, 290219, 292879, 295553, 298247, 300953, 303683, 306431, 309193, 311963, 314761, 317563, 320389, 323243, 326113, 328981, 331889, 334793, 337721, 340661, 343639, 346639, 349637, 352661, 355717, 358793, 361877, 364979, 368111, 371257, 374399, 377581, 380777, 384001, 387227, 390493, 393779, 397073, 400391, 403729, 407083, 410461, 413867, 417293, 420737, 424199, 427681, 431173, 434699, 438241, 441811, 445363, 448969, 452597, 456241, 459913, 463579, 467293, 471007, 474757, 478531, 482323, 486139, 489977, 493817, 497701, 501601, 505523, 509477, 513439, 517417, 521429, 525467, 529531, 533593, 537703, 541831, 545959]

theorem D14_ok : D14.all E699Luc.primeB = true := by decide +kernel

theorem D14_prime : ∀ p ∈ D14, p.Prime :=
  fun p hp => E699Luc.primeB_sound (List.all_eq_true.1 D14_ok p hp)

private def D15 : List ℕ := [550129, 554317, 558539, 562781, 567031, 571321, 575623, 579961, 584303, 588683, 593083, 597497, 601949, 606413, 610913, 615437, 619987, 624541, 629137, 633757, 638371, 643039, 647723, 652429, 657131, 661897, 666683, 671501, 676339, 681179, 686057, 690953, 695881, 700849, 705841, 710851, 715889, 720947, 726023, 731141, 736279, 741431, 746597, 751813, 757063, 762329, 767623, 772949, 778301, 783677, 789077, 794509, 799961, 805421, 810923, 816451, 822013, 827599, 833219, 838853, 844523, 850211, 855937, 861691, 867467, 873263, 879103, 884959, 890843, 896723, 902677, 908653, 914657, 920687, 926747, 932839, 938963, 945103, 951283, 957433, 963667, 969929, 976211, 982493, 988837, 995219, 1001629, 1008043, 1014493, 1020991, 1027519, 1034071, 1040659, 1047281, 1053863, 1060529, 1067239, 1073953, 1080713, 1087487]

theorem D15_ok : D15.all E699Luc.primeB = true := by decide +kernel

theorem D15_prime : ∀ p ∈ D15, p.Prime :=
  fun p hp => E699Luc.primeB_sound (List.all_eq_true.1 D15_ok p hp)

private def D16 : List ℕ := [1094299, 1101143, 1108021, 1114943, 1121899, 1128823, 1135837, 1142881, 1149943, 1157053, 1164193, 1171343, 1178549, 1185749, 1193011, 1200307, 1207627, 1214981, 1222373, 1229783, 1237231, 1244713, 1252219, 1259777, 1267349, 1274941, 1282577, 1290259, 1297979, 1305713, 1313467, 1321283, 1329131, 1337003, 1344907, 1352849, 1360829]

theorem D16_ok : D16.all E699Luc.primeB = true := by decide +kernel

theorem D16_prime : ∀ p ∈ D16, p.Prime :=
  fun p hp => E699Luc.primeB_sound (List.all_eq_true.1 D16_ok p hp)

private def rest3 : List ℕ := D0 ++ D1 ++ D2 ++ D3 ++ D4 ++ D5 ++ D6 ++ D7 ++ D8 ++ D9 ++ D10 ++ D11 ++ D12 ++ D13 ++ D14 ++ D15 ++ D16

private def chain3 : List ℕ := 2 :: rest3

theorem rest3_prime : ∀ p ∈ rest3, p.Prime := List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨D0_prime, D1_prime⟩, D2_prime⟩, D3_prime⟩, D4_prime⟩, D5_prime⟩, D6_prime⟩, D7_prime⟩, D8_prime⟩, D9_prime⟩, D10_prime⟩, D11_prime⟩, D12_prime⟩, D13_prime⟩, D14_prime⟩, D15_prime⟩, D16_prime⟩

theorem chain3_prime : ∀ p ∈ chain3, p.Prime := List.forall_mem_cons.2 ⟨Nat.prime_two, rest3_prime⟩

theorem rest3_last : 1360829 ∈ rest3 := List.mem_append_right _ (by simp [D16])

theorem chain3_ok : pairsAll gapOK3 chain3 = true := by decide +kernel

theorem table3_ok : pairsAll tableOK3 chain3 = true := by decide +kernel


/-- **Erdős 699 for `j ≤ 3i` and `i < 8000`, all `n`.** -/
theorem fin3 (n i j : ℕ) (hi : 1 ≤ i) (hi8 : i < 8000) (hij : i < j) (hjn : j ≤ n / 2)
    (hc : j ≤ 3 * i) :
    ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j) := by
  by_contra hne
  have hcon : ∀ p : ℕ, p.Prime → i ≤ p → ¬ p ∣ Nat.gcd (n.choose i) (n.choose j) :=
    fun p hp hip hd => hne ⟨p, hp, hip, hd⟩
  have hfalse : ∀ {q : ℕ}, q.Prime → q ≤ n → n < q + i → False := by
    intro q hq hqn hw
    obtain ⟨p, hp, hip, hd⟩ := window hi hij hjn hq hqn hw
    exact hcon p hp hip hd
  obtain ⟨c, hc2, hcpi, hpow⟩ := counting hi hij hjn hcon
  have hn0 : 0 < n := by omega
  have hsq := sq_bound hn0 hi hc2 hpow
  -- an a-priori bound on n
  have hnX : n < 1360829 := by
    by_cases h300 : 300 ≤ i
    · have h7c : 7 * c ≤ 2 * i := le_trans (Nat.mul_le_mul_left 7 hcpi) (prime_bound27 h300)
      have h57 := seven_bound hn0 hi h7c hpow
      have : n ^ 5 < 1360829 ^ 5 :=
        calc n ^ 5 ≤ j ^ 7 := h57
          _ ≤ 23997 ^ 7 := Nat.pow_le_pow_left (by omega) 7
          _ < 1360829 ^ 5 := by norm_num
      exact (Nat.pow_lt_pow_iff_left (by norm_num)).1 this
    · by_cases h33 : 33 ≤ i
      · have h3c : 3 * c ≤ i := le_trans (Nat.mul_le_mul_left 3 hcpi) (prime_bound h33)
        have hcube := cube_bound hn0 hi h3c hpow
        have : n ^ 2 < 1360829 ^ 2 :=
          calc n ^ 2 ≤ j ^ 3 := hcube
            _ ≤ 897 ^ 3 := Nat.pow_le_pow_left (by omega) 3
            _ < 1360829 ^ 2 := by norm_num
        exact (Nat.pow_lt_pow_iff_left (by norm_num)).1 this
      · have : j ^ 2 ≤ 96 ^ 2 := Nat.pow_le_pow_left (by omega) 2
        omega
  by_cases h32 : i ≤ 32
  · have hj96 : j ≤ 96 := by omega
    have hn9216 : n ≤ 9216 := le_trans hsq (le_trans (Nat.pow_le_pow_left hj96 2) (by norm_num))
    obtain ⟨a, ha, b, han, hnb, hab⟩ := cover tableOK3 n rest3 2 table3_ok (by omega)
      ⟨1360829, rest3_last, hnX⟩
    have hap := chain3_prime a ha
    by_cases hw : n < a + i
    · exact hfalse hap han hw
    · have hpc : n ^ (i - Nat.primeCounting' i) ≤ j ^ i := by
        have hci : c ≤ i := by omega
        have h1 : n ^ c * n ^ (i - c) ≤ n ^ c * j ^ i := by
          rw [← pow_add, Nat.add_sub_cancel' hci]; exact hpow
        have h2 := Nat.le_of_mul_le_mul_left h1 (Nat.pow_pos hn0)
        exact le_trans (Nat.pow_le_pow_right hn0 (by omega)) h2
      have hwit := tableOK3_sound hab han hnb hi h32 (by omega) (by omega) hij hc hjn hsq hpc
      obtain ⟨p, hp, hip, hd⟩ := witnessB_sound W37_prime (by omega) (by omega) hwit
      exact hcon p hp hip hd
  · obtain ⟨a, ha, b, han, hnb, hab⟩ := cover gapOK3 n rest3 2 chain3_ok (by omega)
      ⟨1360829, rest3_last, hnX⟩
    have hap := chain3_prime a ha
    by_cases hw : n < a + i
    · exact hfalse hap han hw
    · have hig : i ≤ b - a - 1 := by omega
      simp only [gapOK3, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hab
      by_cases h300 : 300 ≤ i
      · have h7c : 7 * c ≤ 2 * i := le_trans (Nat.mul_le_mul_left 7 hcpi) (prime_bound27 h300)
        have h57 := seven_bound hn0 hi h7c hpow
        have hchain : a ^ 5 ≤ 2187 * (b - a - 1) ^ 7 :=
          calc a ^ 5 ≤ n ^ 5 := Nat.pow_le_pow_left han 5
            _ ≤ j ^ 7 := h57
            _ ≤ (3 * (b - a - 1)) ^ 7 := Nat.pow_le_pow_left (by omega) 7
            _ = 2187 * (b - a - 1) ^ 7 := by ring
        rcases hab with (hg | ⟨⟨_, _⟩, hg⟩) | ⟨_, hg⟩ <;> omega
      · have h3c : 3 * c ≤ i := le_trans (Nat.mul_le_mul_left 3 hcpi) (prime_bound (by omega))
        have hcube := cube_bound hn0 hi h3c hpow
        have hc1 : n ^ 2 ≤ 27 * (b - a - 1) ^ 3 :=
          calc n ^ 2 ≤ j ^ 3 := hcube
            _ ≤ (3 * (b - a - 1)) ^ 3 := Nat.pow_le_pow_left (by omega) 3
            _ = 27 * (b - a - 1) ^ 3 := by ring
        have hc2' : n ^ 2 ≤ 897 ^ 3 :=
          le_trans hcube (Nat.pow_le_pow_left (by omega) 3)
        have ha2 : a ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left han 2
        rcases hab with (hg | ⟨⟨_, hg⟩, _⟩) | ⟨ha27, _⟩
        · omega
        · omega
        · have : 27000 ^ 2 < n ^ 2 := Nat.pow_lt_pow_left (by omega) (by norm_num)
          omega

end E699B3
end

/-! ### from B3Main10.lean -/
section
/-! Erdős 699, band `j ≤ 3i`, assembled from the 10/9 window, the tail `n > 10 i` and the finite
part, conditional on the two Chebyshev bounds of round 1. -/

namespace E699B3

theorem band3_of10 (hL : E699N3.LB ((950833 : ℝ) / 1000000) 339)
    (hU : E699N3.UB ((65269 : ℝ) / 62500) 539)
    (n i j : ℕ) (hi : 1 ≤ i) (hij : i < j) (hjn : j ≤ n / 2) (hc : j ≤ 3 * i) :
    ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j) := by
  by_cases hi8 : i < 8000
  · exact fin3 n i j hi hi8 hij hjn hc
  · push_neg at hi8
    by_cases hn : 10 * i < n
    · exact tail3c n i j hi8 hij hjn hc hn
    · push_neg at hn
      obtain ⟨q, hq, hxq, hq10⟩ := E699N3.nagura10 hL hU (n - i) (by omega)
      exact window hi hij hjn hq (by omega) (by omega)

end E699B3
end

/-! ### from final assembly -/
section
namespace E699B3

/-- **Erdős 699 in the range `j ≤ 3 i`** (all `n`, all `i ≥ 1`). -/
theorem erdos699_le_three_mul (n i j : ℕ) (hi : 1 ≤ i) (hij : i < j) (hjn : j ≤ n / 2)
    (hc : j ≤ 3 * i) :
    ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j) :=
  band3_of10 (by simpa only [div_one] using E699N3.LB_L1) (by simpa only [div_one] using E699N3.UB_U1)
    n i j hi hij hjn hc

/-- The `j ≤ 3 i` result in the exact shape of `Erdos699.erdos_699`, restricted to `j ≤ 3 i`. -/
theorem erdos_699_restricted_three_mul :
    ∀ n i j : ℕ, 1 ≤ i → i < j → j ≤ n / 2 → j ≤ 3 * i →
      ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (Nat.choose n i) (Nat.choose n j) :=
  fun n i j hi hij hjn hc => erdos699_le_three_mul n i j hi hij hjn hc

end E699B3

/-! ## The reduction. -/

namespace OMA.R_Erdos699_erdos_699_R3

open Erdos699

/-- The range `3 i < j ≤ 4 i` (all `n`). -/
def H1 : Prop :=
  ∀ n i j : ℕ, 1 ≤ i → 3 * i < j → j ≤ 4 * i → j ≤ n / 2 →
    ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j)

/-- The far range `j > 4 i` (all `n`). -/
def H2 : Prop :=
  ∀ n i j : ℕ, 1 ≤ i → 4 * i < j → j ≤ n / 2 →
    ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j)

/-- The range `j ≤ 3 i` is proved outright (`E699B3.erdos_699_restricted_three_mul`); the rest
splits into `H1` and `H2`. -/
theorem main : H1 → H2 → type_of% @Erdos699.erdos_699 := by
  intro h1 h2 n i j hi hij hjn
  by_cases hc : j ≤ 3 * i
  · exact E699B3.erdos_699_restricted_three_mul n i j hi hij hjn hc
  · by_cases hc4 : j ≤ 4 * i
    · exact h1 n i j hi (by omega) hc4 hjn
    · exact h2 n i j hi (by omega) hjn

end OMA.R_Erdos699_erdos_699_R3
end
