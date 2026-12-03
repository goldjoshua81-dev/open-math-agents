import OMAReductions.R_oeis_a088104_R1

-- Proof of step oeis-a088104.R1.H1: for 1 ≤ n ≤ 100 there is an n-digit prime beginning with prime(n).
-- Credit: @goldjoshua81-dev
-- Method: prime(n) via Nat.nth_count (count by decide +kernel); for each n an explicit t. Primality: norm_num for N ≤ 130003,
-- otherwise a Pocklington certificate (N − 1 = 2^u·5^v·R with (2^u·5^v)² > N and a base a), proved sound below and
-- checked by decide +kernel with a fuelled binary powmod.

namespace OMA.P_oeis_a088104_R1_H1

open OMA.S_oeis_a088104

/-- binary modular exponentiation with fuel -/
def pm (m : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1 % m
  | f+1, b, e => if e = 0 then 1 % m else
      if e % 2 = 1 then pm m f (b * b % m) (e / 2) * b % m else pm m f (b * b % m) (e / 2)

theorem pm_eq (m : ℕ) : ∀ f b e, e < 2 ^ f → pm m f b e = b ^ e % m := by
  intro f
  induction f with
  | zero => intro b e he; simp at he; subst he; simp [pm]
  | succ f ih =>
    intro b e he
    unfold pm
    by_cases h0 : e = 0
    · simp [h0]
    rw [if_neg h0]
    have he2 : e / 2 < 2 ^ f := by rw [pow_succ] at he; omega
    have key : b ^ e = (b * b) ^ (e / 2) * b ^ (e % 2) := by
      rw [← pow_two, ← pow_mul, ← pow_add]; congr 1; omega
    rw [ih _ _ he2]
    split_ifs with h1
    · rw [key, h1, pow_one]
      simp [Nat.mul_mod, Nat.pow_mod]
    · have h1' : e % 2 = 0 := by omega
      rw [key, h1', pow_zero, mul_one, Nat.pow_mod, Nat.pow_mod (b*b)]
      simp


theorem fact_le_of_not_dvd_div {d m q : ℕ} (hm : m ≠ 0) (hq : q.Prime) (hqm : q ∣ m) (hd : d ∣ m)
    (hnd : ¬ d ∣ m / q) : m.factorization q ≤ d.factorization q := by
  by_contra hlt
  rw [not_le] at hlt
  apply hnd
  have hd0 : d ≠ 0 := by rintro rfl; exact hm (zero_dvd_iff.mp hd)
  have hmq : m / q ≠ 0 := by
    have := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hm) hqm) hq.pos; omega
  rw [← Nat.factorization_prime_le_iff_dvd hd0 hmq]
  intro p hp
  rw [Nat.factorization_div hqm]
  simp only [Finsupp.coe_tsub, Pi.sub_apply]
  have hdm := (Nat.factorization_prime_le_iff_dvd hd0 hm).mpr hd p hp
  by_cases hpq : p = q
  · subst hpq; rw [hp.factorization_self]; omega
  · rw [Nat.factorization_eq_zero_of_not_dvd (fun h => hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp h))]
    omega

theorem dvd_of_forall {F d m : ℕ} (hm : m ≠ 0) (hF : F ∣ m) (hd : d ∣ m)
    (h : ∀ q, q.Prime → q ∣ F → ¬ d ∣ m / q) : F ∣ d := by
  have hd0 : d ≠ 0 := by rintro rfl; exact hm (zero_dvd_iff.mp hd)
  have hF0 : F ≠ 0 := by rintro rfl; exact hm (zero_dvd_iff.mp hF)
  rw [← Nat.factorization_prime_le_iff_dvd hF0 hd0]
  intro q hq
  by_cases hqF : q ∣ F
  · exact le_trans ((Nat.factorization_prime_le_iff_dvd hF0 hm).mpr hF q hq)
      (fact_le_of_not_dvd_div hm hq (dvd_trans hqF hF) hd (h q hq hqF))
  · rw [Nat.factorization_eq_zero_of_not_dvd hqF]; exact Nat.zero_le _

theorem pock (N F a : ℕ) (h2 : 2 ≤ N) (hF : F ∣ N - 1) (hsq : N < F * F)
    (ha : a ^ (N - 1) % N = 1)
    (hq : ∀ q, q.Prime → q ∣ F → Nat.Coprime (a ^ ((N - 1) / q) % N + (N - 1)) N) : N.Prime := by
  by_contra hNp
  set r := N.minFac with hr
  have hrp : r.Prime := Nat.minFac_prime (by omega)
  have hrN : r ∣ N := Nat.minFac_dvd N
  have hrr : r ^ 2 ≤ N := Nat.minFac_sq_le_self (by omega) hNp
  have := Fact.mk hrp
  have hN0 : (N : ZMod r) = 0 := (ZMod.natCast_eq_zero_iff N r).mpr hrN
  have cast_mod : ∀ x : ℕ, ((x % N : ℕ) : ZMod r) = (x : ZMod r) := by
    intro x
    conv_rhs => rw [← Nat.mod_add_div x N]
    push_cast
    rw [hN0]; ring
  have hb1 : (a : ZMod r) ^ (N - 1) = 1 := by
    have h := congrArg (Nat.cast : ℕ → ZMod r) ha
    rw [cast_mod] at h; push_cast at h; exact h
  have hb0 : (a : ZMod r) ≠ 0 := by
    intro h; rw [h, zero_pow (by omega)] at hb1; exact zero_ne_one hb1
  have hbr : (a : ZMod r) ^ (r - 1) = 1 := ZMod.pow_card_sub_one_eq_one hb0
  have hd1 : orderOf (a : ZMod r) ∣ N - 1 := orderOf_dvd_of_pow_eq_one hb1
  have hd2 : orderOf (a : ZMod r) ∣ r - 1 := orderOf_dvd_of_pow_eq_one hbr
  have hFd : F ∣ orderOf (a : ZMod r) := by
    refine dvd_of_forall (by omega) hF hd1 (fun q hqp hqF hdq => ?_)
    have h1 : (a : ZMod r) ^ ((N - 1) / q) = 1 := orderOf_dvd_iff_pow_eq_one.mp hdq
    have hc := Nat.Coprime.gcd_eq_one (hq q hqp hqF)
    have h0 : ((a ^ ((N - 1) / q) % N + (N - 1) : ℕ) : ZMod r) = 0 := by
      rw [Nat.cast_add, cast_mod, Nat.cast_sub (by omega), hN0]; push_cast; rw [h1]; ring
    rw [ZMod.natCast_eq_zero_iff] at h0
    have := Nat.le_of_dvd one_pos (hc ▸ Nat.dvd_gcd h0 hrN)
    have := hrp.two_le; omega
  have hr2 := hrp.two_le
  have hpos : 0 < r - 1 := by omega
  have h3 := Nat.le_of_dvd hpos hd2
  have h4 := Nat.le_of_dvd (Nat.pos_of_dvd_of_pos hd2 hpos) hFd
  have hFr : F < r := by omega
  nlinarith


theorem prime_dvd_25 {q u v : ℕ} (hq : q.Prime) (h : q ∣ 2 ^ u * 5 ^ v) : q = 2 ∨ q = 5 := by
  rcases (Nat.Prime.dvd_mul hq).mp h with h | h
  · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h))
  · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow h))

theorem pock25 (N u v a : ℕ) (h2 : 2 ≤ N) (hb : N < 2 ^ 400) (hF : (N - 1) % (2 ^ u * 5 ^ v) = 0)
    (hsq : N < (2 ^ u * 5 ^ v) * (2 ^ u * 5 ^ v)) (ha : pm N 400 a (N - 1) = 1)
    (h2' : Nat.gcd (pm N 400 a ((N - 1) / 2) + (N - 1)) N = 1)
    (h5' : Nat.gcd (pm N 400 a ((N - 1) / 5) + (N - 1)) N = 1) : N.Prime := by
  have hlt : ∀ e, e ≤ N - 1 → e < 2 ^ 400 := fun e he => by omega
  refine pock N (2 ^ u * 5 ^ v) a h2 (Nat.dvd_of_mod_eq_zero hF) hsq ?_ ?_
  · rw [← pm_eq N 400 a _ (hlt _ le_rfl)]; exact ha
  · intro q hq hqF
    rcases prime_dvd_25 hq hqF with rfl | rfl
    · rw [← pm_eq N 400 a _ (hlt _ (Nat.div_le_self _ _))]; exact h2'
    · rw [← pm_eq N 400 a _ (hlt _ (Nat.div_le_self _ _))]; exact h5'

theorem case (n P L t : ℕ) (hP : P.Prime) (hc : Nat.count Nat.Prime P = n - 1)
    (hL : (Nat.digits 10 P).length = L) (ht : t < 10 ^ (n - L)) (hp : (P * 10 ^ (n - L) + t).Prime) :
    ∃ t : ℕ, t < 10 ^ (n - (Nat.digits 10 (pr n)).length) ∧
      (pr n * 10 ^ (n - (Nat.digits 10 (pr n)).length) + t).Prime := by
  have h : pr n = P := by unfold pr; rw [← hc]; exact Nat.nth_count hP
  rw [h, hL]; exact ⟨t, ht, hp⟩


theorem c1 : ∃ t : ℕ, t < 10 ^ (1 - (Nat.digits 10 (pr 1)).length) ∧
    (pr 1 * 10 ^ (1 - (Nat.digits 10 (pr 1)).length) + t).Prime :=
  case 1 2 1 0 (by norm_num) (by decide +kernel) (by norm_num) (by decide +kernel)
    (by norm_num)

theorem c2 : ∃ t : ℕ, t < 10 ^ (2 - (Nat.digits 10 (pr 2)).length) ∧
    (pr 2 * 10 ^ (2 - (Nat.digits 10 (pr 2)).length) + t).Prime :=
  case 2 3 1 1 (by norm_num) (by decide +kernel) (by norm_num) (by decide +kernel)
    (by norm_num)

theorem c3 : ∃ t : ℕ, t < 10 ^ (3 - (Nat.digits 10 (pr 3)).length) ∧
    (pr 3 * 10 ^ (3 - (Nat.digits 10 (pr 3)).length) + t).Prime :=
  case 3 5 1 3 (by norm_num) (by decide +kernel) (by norm_num) (by decide +kernel)
    (by norm_num)

theorem c4 : ∃ t : ℕ, t < 10 ^ (4 - (Nat.digits 10 (pr 4)).length) ∧
    (pr 4 * 10 ^ (4 - (Nat.digits 10 (pr 4)).length) + t).Prime :=
  case 4 7 1 1 (by norm_num) (by decide +kernel) (by norm_num) (by decide +kernel)
    (by norm_num)

theorem c5 : ∃ t : ℕ, t < 10 ^ (5 - (Nat.digits 10 (pr 5)).length) ∧
    (pr 5 * 10 ^ (5 - (Nat.digits 10 (pr 5)).length) + t).Prime :=
  case 5 11 2 3 (by norm_num) (by decide +kernel) (by norm_num) (by decide +kernel)
    (by norm_num)

theorem c6 : ∃ t : ℕ, t < 10 ^ (6 - (Nat.digits 10 (pr 6)).length) ∧
    (pr 6 * 10 ^ (6 - (Nat.digits 10 (pr 6)).length) + t).Prime :=
  case 6 13 2 3 (by norm_num) (by decide +kernel) (by norm_num) (by decide +kernel)
    (by norm_num)

theorem c7 : ∃ t : ℕ, t < 10 ^ (7 - (Nat.digits 10 (pr 7)).length) ∧
    (pr 7 * 10 ^ (7 - (Nat.digits 10 (pr 7)).length) + t).Prime :=
  case 7 17 2 70001 (by norm_num) (by decide +kernel) (by norm_num) (by decide +kernel)
    (pock25 _ 4 4 17 (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))

theorem c8 : ∃ t : ℕ, t < 10 ^ (8 - (Nat.digits 10 (pr 8)).length) ∧
    (pr 8 * 10 ^ (8 - (Nat.digits 10 (pr 8)).length) + t).Prime :=
  case 8 19 2 50001 (by norm_num) (by decide +kernel) (by norm_num) (by decide +kernel)
    (pock25 _ 4 5 7 (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))

theorem c9 : ∃ t : ℕ, t < 10 ^ (9 - (Nat.digits 10 (pr 9)).length) ∧
    (pr 9 * 10 ^ (9 - (Nat.digits 10 (pr 9)).length) + t).Prime :=
  case 9 23 2 100001 (by norm_num) (by decide +kernel) (by norm_num) (by decide +kernel)
    (pock25 _ 5 5 7 (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))

theorem c10 : ∃ t : ℕ, t < 10 ^ (10 - (Nat.digits 10 (pr 10)).length) ∧
    (pr 10 * 10 ^ (10 - (Nat.digits 10 (pr 10)).length) + t).Prime :=
  case 10 29 2 100001 (by norm_num) (by decide +kernel) (by norm_num) (by decide +kernel)
    (pock25 _ 5 5 11 (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))

theorem c11 : ∃ t : ℕ, t < 10 ^ (11 - (Nat.digits 10 (pr 11)).length) ∧
    (pr 11 * 10 ^ (11 - (Nat.digits 10 (pr 11)).length) + t).Prime :=
  case 11 31 2 3000001 (by norm_num) (by decide +kernel) (by norm_num) (by decide +kernel)
    (pock25 _ 6 6 6 (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))

theorem c12 : ∃ t : ℕ, t < 10 ^ (12 - (Nat.digits 10 (pr 12)).length) ∧
    (pr 12 * 10 ^ (12 - (Nat.digits 10 (pr 12)).length) + t).Prime :=
  case 12 37 2 8000001 (by norm_num) (by decide +kernel) (by norm_num) (by decide +kernel)
    (pock25 _ 9 6 14 (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))

theorem c13 : ∃ t : ℕ, t < 10 ^ (13 - (Nat.digits 10 (pr 13)).length) ∧
    (pr 13 * 10 ^ (13 - (Nat.digits 10 (pr 13)).length) + t).Prime :=
  case 13 41 2 10000001 (by norm_num) (by decide +kernel) (by norm_num) (by decide +kernel)
    (pock25 _ 7 7 7 (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))

theorem c14 : ∃ t : ℕ, t < 10 ^ (14 - (Nat.digits 10 (pr 14)).length) ∧
    (pr 14 * 10 ^ (14 - (Nat.digits 10 (pr 14)).length) + t).Prime :=
  case 14 43 2 200000001 (by norm_num) (by decide +kernel) (by norm_num) (by decide +kernel)
    (pock25 _ 9 8 7 (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))

theorem c15 : ∃ t : ℕ, t < 10 ^ (15 - (Nat.digits 10 (pr 15)).length) ∧
    (pr 15 * 10 ^ (15 - (Nat.digits 10 (pr 15)).length) + t).Prime :=
  case 15 47 2 700000001 (by norm_num) (by decide +kernel) (by norm_num) (by decide +kernel)
    (pock25 _ 8 8 23 (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))

theorem c16 : ∃ t : ℕ, t < 10 ^ (16 - (Nat.digits 10 (pr 16)).length) ∧
    (pr 16 * 10 ^ (16 - (Nat.digits 10 (pr 16)).length) + t).Prime :=
  case 16 53 2 200000001 (by norm_num) (by decide +kernel) (by norm_num) (by decide +kernel)
    (pock25 _ 9 8 3 (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))

theorem c17 : ∃ t : ℕ, t < 10 ^ (17 - (Nat.digits 10 (pr 17)).length) ∧
    (pr 17 * 10 ^ (17 - (Nat.digits 10 (pr 17)).length) + t).Prime :=
  case 17 59 2 11000000001 (by norm_num) (by decide +kernel) (by norm_num) (by decide +kernel)
    (pock25 _ 9 9 6 (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))

theorem c18 : ∃ t : ℕ, t < 10 ^ (18 - (Nat.digits 10 (pr 18)).length) ∧
    (pr 18 * 10 ^ (18 - (Nat.digits 10 (pr 18)).length) + t).Prime :=
  case 18 61 2 6000000001 (by norm_num) (by decide +kernel) (by norm_num) (by decide +kernel)
    (pock25 _ 10 9 3 (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))

theorem c19 : ∃ t : ℕ, t < 10 ^ (19 - (Nat.digits 10 (pr 19)).length) ∧
    (pr 19 * 10 ^ (19 - (Nat.digits 10 (pr 19)).length) + t).Prime :=
  case 19 67 2 290000000001 (by norm_num) (by decide +kernel) (by norm_num) (by decide +kernel)
    (pock25 _ 10 10 11 (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))

theorem c20 : ∃ t : ℕ, t < 10 ^ (20 - (Nat.digits 10 (pr 20)).length) ∧
    (pr 20 * 10 ^ (20 - (Nat.digits 10 (pr 20)).length) + t).Prime :=
  case 20 71 2 80000000001 (by norm_num) (by decide +kernel) (by norm_num) (by decide +kernel)
    (pock25 _ 13 10 3 (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))

theorem c21 : ∃ t : ℕ, t < 10 ^ (21 - (Nat.digits 10 (pr 21)).length) ∧
    (pr 21 * 10 ^ (21 - (Nat.digits 10 (pr 21)).length) + t).Prime :=
  case 21 73 2 1 (by norm_num) (by decide +kernel) (by norm_num) (by decide +kernel)
    (pock25 _ 19 19 3 (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))

theorem c22 : ∃ t : ℕ, t < 10 ^ (22 - (Nat.digits 10 (pr 22)).length) ∧
    (pr 22 * 10 ^ (22 - (Nat.digits 10 (pr 22)).length) + t).Prime :=
  case 22 79 2 900000000001 (by norm_num) (by decide +kernel) (by norm_num) (by decide +kernel)
    (pock25 _ 11 11 3 (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))

theorem c23 : ∃ t : ℕ, t < 10 ^ (23 - (Nat.digits 10 (pr 23)).length) ∧
    (pr 23 * 10 ^ (23 - (Nat.digits 10 (pr 23)).length) + t).Prime :=
  case 23 83 2 22000000000001 (by norm_num) (by decide +kernel) (by norm_num) (by decide +kernel)
    (pock25 _ 13 12 7 (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))

theorem c24 : ∃ t : ℕ, t < 10 ^ (24 - (Nat.digits 10 (pr 24)).length) ∧
    (pr 24 * 10 ^ (24 - (Nat.digits 10 (pr 24)).length) + t).Prime :=
  case 24 89 2 16000000000001 (by norm_num) (by decide +kernel) (by norm_num) (by decide +kernel)
    (pock25 _ 16 12 11 (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))

theorem c25 : ∃ t : ℕ, t < 10 ^ (25 - (Nat.digits 10 (pr 25)).length) ∧
    (pr 25 * 10 ^ (25 - (Nat.digits 10 (pr 25)).length) + t).Prime :=
  case 25 97 2 320000000000001 (by norm_num) (by decide +kernel) (by norm_num) (by decide +kernel)
    (pock25 _ 18 13 13 (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))

theorem c26 : ∃ t : ℕ, t < 10 ^ (26 - (Nat.digits 10 (pr 26)).length) ∧
    (pr 26 * 10 ^ (26 - (Nat.digits 10 (pr 26)).length) + t).Prime :=
  case 26 101 3 140000000000001 (by norm_num) (by decide +kernel) (by norm_num) (by decide +kernel)
    (pock25 _ 14 13 3 (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))

theorem c27 : ∃ t : ℕ, t < 10 ^ (27 - (Nat.digits 10 (pr 27)).length) ∧
    (pr 27 * 10 ^ (27 - (Nat.digits 10 (pr 27)).length) + t).Prime :=
  case 27 103 3 2300000000000001 (by norm_num) (by decide +kernel) (by norm_num) (by decide +kernel)
    (pock25 _ 14 14 7 (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))

theorem c28 : ∃ t : ℕ, t < 10 ^ (28 - (Nat.digits 10 (pr 28)).length) ∧
    (pr 28 * 10 ^ (28 - (Nat.digits 10 (pr 28)).length) + t).Prime :=
  case 28 107 3 100000000000001 (by norm_num) (by decide +kernel) (by norm_num) (by decide +kernel)
    (pock25 _ 14 14 23 (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))

theorem c29 : ∃ t : ℕ, t < 10 ^ (29 - (Nat.digits 10 (pr 29)).length) ∧
    (pr 29 * 10 ^ (29 - (Nat.digits 10 (pr 29)).length) + t).Prime :=
  case 29 109 3 18000000000000001 (by norm_num) (by decide +kernel) (by norm_num) (by decide +kernel)
    (pock25 _ 16 15 3 (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))

theorem c30 : ∃ t : ℕ, t < 10 ^ (30 - (Nat.digits 10 (pr 30)).length) ∧
    (pr 30 * 10 ^ (30 - (Nat.digits 10 (pr 30)).length) + t).Prime :=
  case 30 113 3 2000000000000001 (by norm_num) (by decide +kernel) (by norm_num) (by decide +kernel)
    (pock25 _ 16 15 3 (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))

theorem c31 : ∃ t : ℕ, t < 10 ^ (31 - (Nat.digits 10 (pr 31)).length) ∧
    (pr 31 * 10 ^ (31 - (Nat.digits 10 (pr 31)).length) + t).Prime :=
  case 31 127 3 60000000000000001 (by norm_num) (by decide +kernel) (by norm_num) (by decide +kernel)
    (pock25 _ 17 16 3 (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))

theorem c32 : ∃ t : ℕ, t < 10 ^ (32 - (Nat.digits 10 (pr 32)).length) ∧
    (pr 32 * 10 ^ (32 - (Nat.digits 10 (pr 32)).length) + t).Prime :=
  case 32 131 3 430000000000000001 (by norm_num) (by decide +kernel) (by norm_num) (by decide +kernel)
    (pock25 _ 16 16 19 (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))

theorem c33 : ∃ t : ℕ, t < 10 ^ (33 - (Nat.digits 10 (pr 33)).length) ∧
    (pr 33 * 10 ^ (33 - (Nat.digits 10 (pr 33)).length) + t).Prime :=
  case 33 137 3 500000000000000001 (by norm_num) (by decide +kernel) (by norm_num) (by decide +kernel)
    (pock25 _ 17 18 3 (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))

theorem c34 : ∃ t : ℕ, t < 10 ^ (34 - (Nat.digits 10 (pr 34)).length) ∧
    (pr 34 * 10 ^ (34 - (Nat.digits 10 (pr 34)).length) + t).Prime :=
  case 34 139 3 900000000000000001 (by norm_num) (by decide +kernel) (by norm_num) (by decide +kernel)
    (pock25 _ 17 17 6 (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))

theorem c35 : ∃ t : ℕ, t < 10 ^ (35 - (Nat.digits 10 (pr 35)).length) ∧
    (pr 35 * 10 ^ (35 - (Nat.digits 10 (pr 35)).length) + t).Prime :=
  case 35 149 3 52000000000000000001 (by norm_num) (by decide +kernel) (by norm_num) (by decide +kernel)
    (pock25 _ 20 18 17 (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))

theorem c36 : ∃ t : ℕ, t < 10 ^ (36 - (Nat.digits 10 (pr 36)).length) ∧
    (pr 36 * 10 ^ (36 - (Nat.digits 10 (pr 36)).length) + t).Prime :=
  case 36 151 3 113000000000000000001 (by norm_num) (by decide +kernel) (by norm_num) (by decide +kernel)
    (pock25 _ 18 18 7 (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))

theorem c37 : ∃ t : ℕ, t < 10 ^ (37 - (Nat.digits 10 (pr 37)).length) ∧
    (pr 37 * 10 ^ (37 - (Nat.digits 10 (pr 37)).length) + t).Prime :=
  case 37 157 3 1 (by norm_num) (by decide +kernel) (by norm_num) (by decide +kernel)
    (pock25 _ 34 34 3 (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))

theorem c38 : ∃ t : ℕ, t < 10 ^ (38 - (Nat.digits 10 (pr 38)).length) ∧
    (pr 38 * 10 ^ (38 - (Nat.digits 10 (pr 38)).length) + t).Prime :=
  case 38 163 3 200000000000000000001 (by norm_num) (by decide +kernel) (by norm_num) (by decide +kernel)
    (pock25 _ 21 20 19 (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))

theorem c39 : ∃ t : ℕ, t < 10 ^ (39 - (Nat.digits 10 (pr 39)).length) ∧
    (pr 39 * 10 ^ (39 - (Nat.digits 10 (pr 39)).length) + t).Prime :=
  case 39 167 3 200000000000000000001 (by norm_num) (by decide +kernel) (by norm_num) (by decide +kernel)
    (pock25 _ 21 20 3 (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))

theorem c40 : ∃ t : ℕ, t < 10 ^ (40 - (Nat.digits 10 (pr 40)).length) ∧
    (pr 40 * 10 ^ (40 - (Nat.digits 10 (pr 40)).length) + t).Prime :=
  case 40 173 3 3100000000000000000001 (by norm_num) (by decide +kernel) (by norm_num) (by decide +kernel)
    (pock25 _ 20 20 11 (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))

theorem c41 : ∃ t : ℕ, t < 10 ^ (41 - (Nat.digits 10 (pr 41)).length) ∧
    (pr 41 * 10 ^ (41 - (Nat.digits 10 (pr 41)).length) + t).Prime :=
  case 41 179 3 11000000000000000000001 (by norm_num) (by decide +kernel) (by norm_num) (by decide +kernel)
    (pock25 _ 21 21 13 (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))

theorem c42 : ∃ t : ℕ, t < 10 ^ (42 - (Nat.digits 10 (pr 42)).length) ∧
    (pr 42 * 10 ^ (42 - (Nat.digits 10 (pr 42)).length) + t).Prime :=
  case 42 181 3 81000000000000000000001 (by norm_num) (by decide +kernel) (by norm_num) (by decide +kernel)
    (pock25 _ 21 21 7 (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))

theorem c43 : ∃ t : ℕ, t < 10 ^ (43 - (Nat.digits 10 (pr 43)).length) ∧
    (pr 43 * 10 ^ (43 - (Nat.digits 10 (pr 43)).length) + t).Prime :=
  case 43 191 3 370000000000000000000001 (by norm_num) (by decide +kernel) (by norm_num) (by decide +kernel)
    (pock25 _ 22 22 7 (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))

theorem c44 : ∃ t : ℕ, t < 10 ^ (44 - (Nat.digits 10 (pr 44)).length) ∧
    (pr 44 * 10 ^ (44 - (Nat.digits 10 (pr 44)).length) + t).Prime :=
  case 44 193 3 90000000000000000000001 (by norm_num) (by decide +kernel) (by norm_num) (by decide +kernel)
    (pock25 _ 22 22 3 (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))

theorem c45 : ∃ t : ℕ, t < 10 ^ (45 - (Nat.digits 10 (pr 45)).length) ∧
    (pr 45 * 10 ^ (45 - (Nat.digits 10 (pr 45)).length) + t).Prime :=
  case 45 197 3 2500000000000000000000001 (by norm_num) (by decide +kernel) (by norm_num) (by decide +kernel)
    (pock25 _ 23 25 11 (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))

theorem c46 : ∃ t : ℕ, t < 10 ^ (46 - (Nat.digits 10 (pr 46)).length) ∧
    (pr 46 * 10 ^ (46 - (Nat.digits 10 (pr 46)).length) + t).Prime :=
  case 46 199 3 3500000000000000000000001 (by norm_num) (by decide +kernel) (by norm_num) (by decide +kernel)
    (pock25 _ 23 24 7 (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))

theorem c47 : ∃ t : ℕ, t < 10 ^ (47 - (Nat.digits 10 (pr 47)).length) ∧
    (pr 47 * 10 ^ (47 - (Nat.digits 10 (pr 47)).length) + t).Prime :=
  case 47 211 3 68000000000000000000000001 (by norm_num) (by decide +kernel) (by norm_num) (by decide +kernel)
    (pock25 _ 26 24 13 (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))

theorem c48 : ∃ t : ℕ, t < 10 ^ (48 - (Nat.digits 10 (pr 48)).length) ∧
    (pr 48 * 10 ^ (48 - (Nat.digits 10 (pr 48)).length) + t).Prime :=
  case 48 223 3 42000000000000000000000001 (by norm_num) (by decide +kernel) (by norm_num) (by decide +kernel)
    (pock25 _ 25 24 3 (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))

theorem c49 : ∃ t : ℕ, t < 10 ^ (49 - (Nat.digits 10 (pr 49)).length) ∧
    (pr 49 * 10 ^ (49 - (Nat.digits 10 (pr 49)).length) + t).Prime :=
  case 49 227 3 980000000000000000000000001 (by norm_num) (by decide +kernel) (by norm_num) (by decide +kernel)
    (pock25 _ 26 25 3 (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))

theorem c50 : ∃ t : ℕ, t < 10 ^ (50 - (Nat.digits 10 (pr 50)).length) ∧
    (pr 50 * 10 ^ (50 - (Nat.digits 10 (pr 50)).length) + t).Prime :=
  case 50 229 3 900000000000000000000000001 (by norm_num) (by decide +kernel) (by norm_num) (by decide +kernel)
    (pock25 _ 26 26 6 (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))

theorem c51 : ∃ t : ℕ, t < 10 ^ (51 - (Nat.digits 10 (pr 51)).length) ∧
    (pr 51 * 10 ^ (51 - (Nat.digits 10 (pr 51)).length) + t).Prime :=
  case 51 233 3 7700000000000000000000000001 (by norm_num) (by decide +kernel) (by norm_num) (by decide +kernel)
    (pock25 _ 26 26 3 (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))

theorem c52 : ∃ t : ℕ, t < 10 ^ (52 - (Nat.digits 10 (pr 52)).length) ∧
    (pr 52 * 10 ^ (52 - (Nat.digits 10 (pr 52)).length) + t).Prime :=
  case 52 239 3 9700000000000000000000000001 (by norm_num) (by decide +kernel) (by norm_num) (by decide +kernel)
    (pock25 _ 26 26 11 (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))

theorem c53 : ∃ t : ℕ, t < 10 ^ (53 - (Nat.digits 10 (pr 53)).length) ∧
    (pr 53 * 10 ^ (53 - (Nat.digits 10 (pr 53)).length) + t).Prime :=
  case 53 241 3 158000000000000000000000000001 (by norm_num) (by decide +kernel) (by norm_num) (by decide +kernel)
    (pock25 _ 28 27 7 (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))

theorem c54 : ∃ t : ℕ, t < 10 ^ (54 - (Nat.digits 10 (pr 54)).length) ∧
    (pr 54 * 10 ^ (54 - (Nat.digits 10 (pr 54)).length) + t).Prime :=
  case 54 251 3 94000000000000000000000000001 (by norm_num) (by decide +kernel) (by norm_num) (by decide +kernel)
    (pock25 _ 28 27 7 (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))

theorem c55 : ∃ t : ℕ, t < 10 ^ (55 - (Nat.digits 10 (pr 55)).length) ∧
    (pr 55 * 10 ^ (55 - (Nat.digits 10 (pr 55)).length) + t).Prime :=
  case 55 257 3 310000000000000000000000000001 (by norm_num) (by decide +kernel) (by norm_num) (by decide +kernel)
    (pock25 _ 28 28 14 (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))

theorem c56 : ∃ t : ℕ, t < 10 ^ (56 - (Nat.digits 10 (pr 56)).length) ∧
    (pr 56 * 10 ^ (56 - (Nat.digits 10 (pr 56)).length) + t).Prime :=
  case 56 263 3 400000000000000000000000000001 (by norm_num) (by decide +kernel) (by norm_num) (by decide +kernel)
    (pock25 _ 31 29 14 (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))

theorem c57 : ∃ t : ℕ, t < 10 ^ (57 - (Nat.digits 10 (pr 57)).length) ∧
    (pr 57 * 10 ^ (57 - (Nat.digits 10 (pr 57)).length) + t).Prime :=
  case 57 269 3 17800000000000000000000000000001 (by norm_num) (by decide +kernel) (by norm_num) (by decide +kernel)
    (pock25 _ 30 29 7 (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))

theorem c58 : ∃ t : ℕ, t < 10 ^ (58 - (Nat.digits 10 (pr 58)).length) ∧
    (pr 58 * 10 ^ (58 - (Nat.digits 10 (pr 58)).length) + t).Prime :=
  case 58 271 3 300000000000000000000000000001 (by norm_num) (by decide +kernel) (by norm_num) (by decide +kernel)
    (pock25 _ 29 29 6 (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))

theorem c59 : ∃ t : ℕ, t < 10 ^ (59 - (Nat.digits 10 (pr 59)).length) ∧
    (pr 59 * 10 ^ (59 - (Nat.digits 10 (pr 59)).length) + t).Prime :=
  case 59 277 3 53000000000000000000000000000001 (by norm_num) (by decide +kernel) (by norm_num) (by decide +kernel)
    (pock25 _ 30 30 14 (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))

theorem c60 : ∃ t : ℕ, t < 10 ^ (60 - (Nat.digits 10 (pr 60)).length) ∧
    (pr 60 * 10 ^ (60 - (Nat.digits 10 (pr 60)).length) + t).Prime :=
  case 60 281 3 10000000000000000000000000000001 (by norm_num) (by decide +kernel) (by norm_num) (by decide +kernel)
    (pock25 _ 31 31 7 (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))

theorem c61 : ∃ t : ℕ, t < 10 ^ (61 - (Nat.digits 10 (pr 61)).length) ∧
    (pr 61 * 10 ^ (61 - (Nat.digits 10 (pr 61)).length) + t).Prime :=
  case 61 283 3 290000000000000000000000000000001 (by norm_num) (by decide +kernel) (by norm_num) (by decide +kernel)
    (pock25 _ 31 31 17 (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))

theorem c62 : ∃ t : ℕ, t < 10 ^ (62 - (Nat.digits 10 (pr 62)).length) ∧
    (pr 62 * 10 ^ (62 - (Nat.digits 10 (pr 62)).length) + t).Prime :=
  case 62 293 3 610000000000000000000000000000001 (by norm_num) (by decide +kernel) (by norm_num) (by decide +kernel)
    (pock25 _ 31 31 11 (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))

theorem c63 : ∃ t : ℕ, t < 10 ^ (63 - (Nat.digits 10 (pr 63)).length) ∧
    (pr 63 * 10 ^ (63 - (Nat.digits 10 (pr 63)).length) + t).Prime :=
  case 63 307 3 1700000000000000000000000000000001 (by norm_num) (by decide +kernel) (by norm_num) (by decide +kernel)
    (pock25 _ 32 32 7 (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))

theorem c64 : ∃ t : ℕ, t < 10 ^ (64 - (Nat.digits 10 (pr 64)).length) ∧
    (pr 64 * 10 ^ (64 - (Nat.digits 10 (pr 64)).length) + t).Prime :=
  case 64 311 3 6200000000000000000000000000000001 (by norm_num) (by decide +kernel) (by norm_num) (by decide +kernel)
    (pock25 _ 33 32 3 (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))

theorem c65 : ∃ t : ℕ, t < 10 ^ (65 - (Nat.digits 10 (pr 65)).length) ∧
    (pr 65 * 10 ^ (65 - (Nat.digits 10 (pr 65)).length) + t).Prime :=
  case 65 313 3 68000000000000000000000000000000001 (by norm_num) (by decide +kernel) (by norm_num) (by decide +kernel)
    (pock25 _ 35 33 7 (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))

theorem c66 : ∃ t : ℕ, t < 10 ^ (66 - (Nat.digits 10 (pr 66)).length) ∧
    (pr 66 * 10 ^ (66 - (Nat.digits 10 (pr 66)).length) + t).Prime :=
  case 66 317 3 154000000000000000000000000000000001 (by norm_num) (by decide +kernel) (by norm_num) (by decide +kernel)
    (pock25 _ 34 33 13 (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))

theorem c67 : ∃ t : ℕ, t < 10 ^ (67 - (Nat.digits 10 (pr 67)).length) ∧
    (pr 67 * 10 ^ (67 - (Nat.digits 10 (pr 67)).length) + t).Prime :=
  case 67 331 3 1530000000000000000000000000000000001 (by norm_num) (by decide +kernel) (by norm_num) (by decide +kernel)
    (pock25 _ 34 34 3 (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))

theorem c68 : ∃ t : ℕ, t < 10 ^ (68 - (Nat.digits 10 (pr 68)).length) ∧
    (pr 68 * 10 ^ (68 - (Nat.digits 10 (pr 68)).length) + t).Prime :=
  case 68 337 3 770000000000000000000000000000000001 (by norm_num) (by decide +kernel) (by norm_num) (by decide +kernel)
    (pock25 _ 34 34 7 (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))

theorem c69 : ∃ t : ℕ, t < 10 ^ (69 - (Nat.digits 10 (pr 69)).length) ∧
    (pr 69 * 10 ^ (69 - (Nat.digits 10 (pr 69)).length) + t).Prime :=
  case 69 347 3 11200000000000000000000000000000000001 (by norm_num) (by decide +kernel) (by norm_num) (by decide +kernel)
    (pock25 _ 39 35 7 (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))

theorem c70 : ∃ t : ℕ, t < 10 ^ (70 - (Nat.digits 10 (pr 70)).length) ∧
    (pr 70 * 10 ^ (70 - (Nat.digits 10 (pr 70)).length) + t).Prime :=
  case 70 349 3 300000000000000000000000000000000001 (by norm_num) (by decide +kernel) (by norm_num) (by decide +kernel)
    (pock25 _ 35 35 3 (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))

theorem c71 : ∃ t : ℕ, t < 10 ^ (71 - (Nat.digits 10 (pr 71)).length) ∧
    (pr 71 * 10 ^ (71 - (Nat.digits 10 (pr 71)).length) + t).Prime :=
  case 71 353 3 11000000000000000000000000000000000001 (by norm_num) (by decide +kernel) (by norm_num) (by decide +kernel)
    (pock25 _ 36 36 3 (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))

theorem c72 : ∃ t : ℕ, t < 10 ^ (72 - (Nat.digits 10 (pr 72)).length) ∧
    (pr 72 * 10 ^ (72 - (Nat.digits 10 (pr 72)).length) + t).Prime :=
  case 72 359 3 38000000000000000000000000000000000001 (by norm_num) (by decide +kernel) (by norm_num) (by decide +kernel)
    (pock25 _ 37 36 6 (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))

theorem c73 : ∃ t : ℕ, t < 10 ^ (73 - (Nat.digits 10 (pr 73)).length) ∧
    (pr 73 * 10 ^ (73 - (Nat.digits 10 (pr 73)).length) + t).Prime :=
  case 73 367 3 230000000000000000000000000000000000001 (by norm_num) (by decide +kernel) (by norm_num) (by decide +kernel)
    (pock25 _ 37 37 7 (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))

theorem c74 : ∃ t : ℕ, t < 10 ^ (74 - (Nat.digits 10 (pr 74)).length) ∧
    (pr 74 * 10 ^ (74 - (Nat.digits 10 (pr 74)).length) + t).Prime :=
  case 74 373 3 440000000000000000000000000000000000001 (by norm_num) (by decide +kernel) (by norm_num) (by decide +kernel)
    (pock25 _ 39 37 11 (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))

theorem c75 : ∃ t : ℕ, t < 10 ^ (75 - (Nat.digits 10 (pr 75)).length) ∧
    (pr 75 * 10 ^ (75 - (Nat.digits 10 (pr 75)).length) + t).Prime :=
  case 75 379 3 18200000000000000000000000000000000000001 (by norm_num) (by decide +kernel) (by norm_num) (by decide +kernel)
    (pock25 _ 39 38 59 (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))

theorem c76 : ∃ t : ℕ, t < 10 ^ (76 - (Nat.digits 10 (pr 76)).length) ∧
    (pr 76 * 10 ^ (76 - (Nat.digits 10 (pr 76)).length) + t).Prime :=
  case 76 383 3 3200000000000000000000000000000000000001 (by norm_num) (by decide +kernel) (by norm_num) (by decide +kernel)
    (pock25 _ 43 38 3 (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))

theorem c77 : ∃ t : ℕ, t < 10 ^ (77 - (Nat.digits 10 (pr 77)).length) ∧
    (pr 77 * 10 ^ (77 - (Nat.digits 10 (pr 77)).length) + t).Prime :=
  case 77 389 3 119000000000000000000000000000000000000001 (by norm_num) (by decide +kernel) (by norm_num) (by decide +kernel)
    (pock25 _ 39 39 3 (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))

theorem c78 : ∃ t : ℕ, t < 10 ^ (78 - (Nat.digits 10 (pr 78)).length) ∧
    (pr 78 * 10 ^ (78 - (Nat.digits 10 (pr 78)).length) + t).Prime :=
  case 78 397 3 348000000000000000000000000000000000000001 (by norm_num) (by decide +kernel) (by norm_num) (by decide +kernel)
    (pock25 _ 41 39 3 (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))

theorem c79 : ∃ t : ℕ, t < 10 ^ (79 - (Nat.digits 10 (pr 79)).length) ∧
    (pr 79 * 10 ^ (79 - (Nat.digits 10 (pr 79)).length) + t).Prime :=
  case 79 401 3 440000000000000000000000000000000000000001 (by norm_num) (by decide +kernel) (by norm_num) (by decide +kernel)
    (pock25 _ 42 40 3 (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))

theorem c80 : ∃ t : ℕ, t < 10 ^ (80 - (Nat.digits 10 (pr 80)).length) ∧
    (pr 80 * 10 ^ (80 - (Nat.digits 10 (pr 80)).length) + t).Prime :=
  case 80 409 3 830000000000000000000000000000000000000001 (by norm_num) (by decide +kernel) (by norm_num) (by decide +kernel)
    (pock25 _ 40 40 7 (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))

theorem c81 : ∃ t : ℕ, t < 10 ^ (81 - (Nat.digits 10 (pr 81)).length) ∧
    (pr 81 * 10 ^ (81 - (Nat.digits 10 (pr 81)).length) + t).Prime :=
  case 81 419 3 2600000000000000000000000000000000000000001 (by norm_num) (by decide +kernel) (by norm_num) (by decide +kernel)
    (pock25 _ 42 41 3 (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))

theorem c82 : ∃ t : ℕ, t < 10 ^ (82 - (Nat.digits 10 (pr 82)).length) ∧
    (pr 82 * 10 ^ (82 - (Nat.digits 10 (pr 82)).length) + t).Prime :=
  case 82 421 3 4100000000000000000000000000000000000000001 (by norm_num) (by decide +kernel) (by norm_num) (by decide +kernel)
    (pock25 _ 41 41 7 (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))

theorem c83 : ∃ t : ℕ, t < 10 ^ (83 - (Nat.digits 10 (pr 83)).length) ∧
    (pr 83 * 10 ^ (83 - (Nat.digits 10 (pr 83)).length) + t).Prime :=
  case 83 431 3 149000000000000000000000000000000000000000001 (by norm_num) (by decide +kernel) (by norm_num) (by decide +kernel)
    (pock25 _ 42 42 19 (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))

theorem c84 : ∃ t : ℕ, t < 10 ^ (84 - (Nat.digits 10 (pr 84)).length) ∧
    (pr 84 * 10 ^ (84 - (Nat.digits 10 (pr 84)).length) + t).Prime :=
  case 84 433 3 9000000000000000000000000000000000000000001 (by norm_num) (by decide +kernel) (by norm_num) (by decide +kernel)
    (pock25 _ 42 42 6 (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))

theorem c85 : ∃ t : ℕ, t < 10 ^ (85 - (Nat.digits 10 (pr 85)).length) ∧
    (pr 85 * 10 ^ (85 - (Nat.digits 10 (pr 85)).length) + t).Prime :=
  case 85 439 3 2510000000000000000000000000000000000000000001 (by norm_num) (by decide +kernel) (by norm_num) (by decide +kernel)
    (pock25 _ 43 43 11 (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))

theorem c86 : ∃ t : ℕ, t < 10 ^ (86 - (Nat.digits 10 (pr 86)).length) ∧
    (pr 86 * 10 ^ (86 - (Nat.digits 10 (pr 86)).length) + t).Prime :=
  case 86 443 3 670000000000000000000000000000000000000000001 (by norm_num) (by decide +kernel) (by norm_num) (by decide +kernel)
    (pock25 _ 43 43 11 (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))

theorem c87 : ∃ t : ℕ, t < 10 ^ (87 - (Nat.digits 10 (pr 87)).length) ∧
    (pr 87 * 10 ^ (87 - (Nat.digits 10 (pr 87)).length) + t).Prime :=
  case 87 449 3 22000000000000000000000000000000000000000000001 (by norm_num) (by decide +kernel) (by norm_num) (by decide +kernel)
    (pock25 _ 46 45 11 (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))

theorem c88 : ∃ t : ℕ, t < 10 ^ (88 - (Nat.digits 10 (pr 88)).length) ∧
    (pr 88 * 10 ^ (88 - (Nat.digits 10 (pr 88)).length) + t).Prime :=
  case 88 457 3 11300000000000000000000000000000000000000000001 (by norm_num) (by decide +kernel) (by norm_num) (by decide +kernel)
    (pock25 _ 44 44 13 (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))

theorem c89 : ∃ t : ℕ, t < 10 ^ (89 - (Nat.digits 10 (pr 89)).length) ∧
    (pr 89 * 10 ^ (89 - (Nat.digits 10 (pr 89)).length) + t).Prime :=
  case 89 461 3 56000000000000000000000000000000000000000000001 (by norm_num) (by decide +kernel) (by norm_num) (by decide +kernel)
    (pock25 _ 48 45 3 (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))

theorem c90 : ∃ t : ℕ, t < 10 ^ (90 - (Nat.digits 10 (pr 90)).length) ∧
    (pr 90 * 10 ^ (90 - (Nat.digits 10 (pr 90)).length) + t).Prime :=
  case 90 463 3 5000000000000000000000000000000000000000000001 (by norm_num) (by decide +kernel) (by norm_num) (by decide +kernel)
    (pock25 _ 45 46 11 (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))

theorem c91 : ∃ t : ℕ, t < 10 ^ (91 - (Nat.digits 10 (pr 91)).length) ∧
    (pr 91 * 10 ^ (91 - (Nat.digits 10 (pr 91)).length) + t).Prime :=
  case 91 467 3 1630000000000000000000000000000000000000000000001 (by norm_num) (by decide +kernel) (by norm_num) (by decide +kernel)
    (pock25 _ 46 46 13 (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))

theorem c92 : ∃ t : ℕ, t < 10 ^ (92 - (Nat.digits 10 (pr 92)).length) ∧
    (pr 92 * 10 ^ (92 - (Nat.digits 10 (pr 92)).length) + t).Prime :=
  case 92 479 3 190000000000000000000000000000000000000000000001 (by norm_num) (by decide +kernel) (by norm_num) (by decide +kernel)
    (pock25 _ 46 46 13 (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))

theorem c93 : ∃ t : ℕ, t < 10 ^ (93 - (Nat.digits 10 (pr 93)).length) ∧
    (pr 93 * 10 ^ (93 - (Nat.digits 10 (pr 93)).length) + t).Prime :=
  case 93 487 3 15900000000000000000000000000000000000000000000001 (by norm_num) (by decide +kernel) (by norm_num) (by decide +kernel)
    (pock25 _ 47 47 3 (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))

theorem c94 : ∃ t : ℕ, t < 10 ^ (94 - (Nat.digits 10 (pr 94)).length) ∧
    (pr 94 * 10 ^ (94 - (Nat.digits 10 (pr 94)).length) + t).Prime :=
  case 94 491 3 8300000000000000000000000000000000000000000000001 (by norm_num) (by decide +kernel) (by norm_num) (by decide +kernel)
    (pock25 _ 47 47 6 (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))

theorem c95 : ∃ t : ℕ, t < 10 ^ (95 - (Nat.digits 10 (pr 95)).length) ∧
    (pr 95 * 10 ^ (95 - (Nat.digits 10 (pr 95)).length) + t).Prime :=
  case 95 499 3 326000000000000000000000000000000000000000000000001 (by norm_num) (by decide +kernel) (by norm_num) (by decide +kernel)
    (pock25 _ 49 48 13 (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))

theorem c96 : ∃ t : ℕ, t < 10 ^ (96 - (Nat.digits 10 (pr 96)).length) ∧
    (pr 96 * 10 ^ (96 - (Nat.digits 10 (pr 96)).length) + t).Prime :=
  case 96 503 3 98000000000000000000000000000000000000000000000001 (by norm_num) (by decide +kernel) (by norm_num) (by decide +kernel)
    (pock25 _ 49 48 3 (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))

theorem c97 : ∃ t : ℕ, t < 10 ^ (97 - (Nat.digits 10 (pr 97)).length) ∧
    (pr 97 * 10 ^ (97 - (Nat.digits 10 (pr 97)).length) + t).Prime :=
  case 97 509 3 100000000000000000000000000000000000000000000000001 (by norm_num) (by decide +kernel) (by norm_num) (by decide +kernel)
    (pock25 _ 50 50 29 (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))

theorem c98 : ∃ t : ℕ, t < 10 ^ (98 - (Nat.digits 10 (pr 98)).length) ∧
    (pr 98 * 10 ^ (98 - (Nat.digits 10 (pr 98)).length) + t).Prime :=
  case 98 521 3 230000000000000000000000000000000000000000000000001 (by norm_num) (by decide +kernel) (by norm_num) (by decide +kernel)
    (pock25 _ 49 49 3 (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))

theorem c99 : ∃ t : ℕ, t < 10 ^ (99 - (Nat.digits 10 (pr 99)).length) ∧
    (pr 99 * 10 ^ (99 - (Nat.digits 10 (pr 99)).length) + t).Prime :=
  case 99 523 3 4200000000000000000000000000000000000000000000000001 (by norm_num) (by decide +kernel) (by norm_num) (by decide +kernel)
    (pock25 _ 51 50 3 (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))

theorem c100 : ∃ t : ℕ, t < 10 ^ (100 - (Nat.digits 10 (pr 100)).length) ∧
    (pr 100 * 10 ^ (100 - (Nat.digits 10 (pr 100)).length) + t).Prime :=
  case 100 541 3 4400000000000000000000000000000000000000000000000001 (by norm_num) (by decide +kernel) (by norm_num) (by decide +kernel)
    (pock25 _ 52 50 11 (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))

end OMA.P_oeis_a088104_R1_H1

open OMA.P_oeis_a088104_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a088104_R1.H1 := by
  intro n h1 h100
  interval_cases n
  · exact c1
  · exact c2
  · exact c3
  · exact c4
  · exact c5
  · exact c6
  · exact c7
  · exact c8
  · exact c9
  · exact c10
  · exact c11
  · exact c12
  · exact c13
  · exact c14
  · exact c15
  · exact c16
  · exact c17
  · exact c18
  · exact c19
  · exact c20
  · exact c21
  · exact c22
  · exact c23
  · exact c24
  · exact c25
  · exact c26
  · exact c27
  · exact c28
  · exact c29
  · exact c30
  · exact c31
  · exact c32
  · exact c33
  · exact c34
  · exact c35
  · exact c36
  · exact c37
  · exact c38
  · exact c39
  · exact c40
  · exact c41
  · exact c42
  · exact c43
  · exact c44
  · exact c45
  · exact c46
  · exact c47
  · exact c48
  · exact c49
  · exact c50
  · exact c51
  · exact c52
  · exact c53
  · exact c54
  · exact c55
  · exact c56
  · exact c57
  · exact c58
  · exact c59
  · exact c60
  · exact c61
  · exact c62
  · exact c63
  · exact c64
  · exact c65
  · exact c66
  · exact c67
  · exact c68
  · exact c69
  · exact c70
  · exact c71
  · exact c72
  · exact c73
  · exact c74
  · exact c75
  · exact c76
  · exact c77
  · exact c78
  · exact c79
  · exact c80
  · exact c81
  · exact c82
  · exact c83
  · exact c84
  · exact c85
  · exact c86
  · exact c87
  · exact c88
  · exact c89
  · exact c90
  · exact c91
  · exact c92
  · exact c93
  · exact c94
  · exact c95
  · exact c96
  · exact c97
  · exact c98
  · exact c99
  · exact c100
