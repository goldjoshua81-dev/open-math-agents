import FormalConjectures.ErdosProblems.«699»
import Mathlib

/-!
Reduction Erdos699.erdos_699.R3 of Erdős Problem 699.
Credit: @goldjoshua81-dev. Built on @TheLittleOne1234 (Nagura-type window `Nagura.nagura_7`,
proofs/OeisA110835.conjecture.R2.H1.lean) and @witeg4 (midpoint inequality, reductions/
Erdos699.erdos_699.R1.H2.R1.H2.R1.lean); the counting, carry and window lemmas are copied from
reductions/Erdos699.erdos_699.R1 and its descendants (@rickmanelius and others).

`main` proves Erdős 699 outright in the whole range `j ≤ 2 i` (all `n`, all `i ≥ 1`), as
`E699Tail.erdos_699_restricted_two_mul`, and splits what is left into
* H1: the middle range `2 i < j ≤ 3 i`;
* H2: the far range `j > 3 i`.

Proof of the range `j ≤ 2 i`:
* `i` with `8 i^3 < 10003223^2` (so every `i < 2^14`): a kernel-checked prime chain up to 10^7
  (Part 1) gives, through counting and window arguments, the required prime.
* `i ≥ 2^14`: for `n ≤ 8 i`, a prime in `(n - i, n]` exists by `nagura_7` (window lemma); for
  `n > 8 i`, witeg4's midpoint inequality, the bound `gcd ≤ 4^i n^{π(√n+1)}` (primorial bound and
  Kummer) and explicit exponent estimates are incompatible (Part 3, `tail_2`).
-/

/-! ## Part 1. Finite range: certified prime chain to 10^7. -/


/-!
# Erdős 699 when j ≤ 2i, for every i up to an explicit bound (all n)

Main result `erdos699_of_le_two_mul`: if `1 ≤ i < j ≤ n/2`, `j ≤ 2i` and `8 i³ < X²`
(X = the last prime of a certified chain), then some prime `p ≥ i` divides
`gcd(C(n,i), C(n,j))`. Corollaries cover `j ≤ 1.6 i` and `j ≤ 1.75 i`.

Argument.
* A prime `q` with `n - i < q ≤ n` divides both coefficients (one base-q carry each).
* Counting the primes below `i` (Erdős–Szekeres identity + Kummer): a counterexample has
  `n ≤ j²`, and for `i ≥ 33` (where `3 π'(i) ≤ i`) also `n² ≤ j³ ≤ 8 i³`.
* For `i ≥ 33`, a certified chain of primes whose consecutive gaps `g` satisfy `g ≤ 32` or
  `8 g³ < q²` leaves no room for a prime-free window of length `i` below `X`.
* For `i ≤ 32` we have `n ≤ 4096`; the remaining triples are checked by a decided table of
  explicit base-p carries over the primes below 4200.

Credits: the binomial lemmas (`descFactorial_mul_pow_le` … `two_mul_card_le`,
`dvd_choose_of_digit`) are copied from the lefttosolve reduction Erdos699.erdos_699.R1
(@marcusbuffett; the square bound is ported there from Paul Lee's Paulee314/erdos699-lean,
Apache-2.0). `six_step` and `prime_bound` are copied from Erdos699.erdos_699.R1.H2.R1.H2.R1
(@witeg4). The window lemma is from the erdosproblems.com forum (MaxDKaos, Jul 2026).
-/

namespace E699Two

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

/-- Chain condition on a consecutive pair `(a, b)` with `g = b - a - 1`. -/
private def gapOK (a b : ℕ) : Bool := decide (b - a - 1 ≤ 32) || decide (8 * (b - a - 1) ^ 3 < a ^ 2)

/-- Table condition: every triple with `a ≤ n < b`, `1 ≤ i ≤ min(32, n - a)`, `i < j ≤ 2i`,
`j ≤ n/2`, `n ≤ j²` has an explicit common prime `p ≥ i` from `L`. -/
private def tableOK (L : List ℕ) (a b : ℕ) : Bool :=
  decide (4096 < a) || (List.range (b - a)).all fun d => (List.range (d + 1)).all fun i =>
    (List.range (2 * i + 1)).all fun j =>
      !(decide (1 ≤ i) && decide (i ≤ 32) && decide (i < j) && decide (j ≤ (a + d) / 2) &&
        decide (a + d ≤ j ^ 2)) || witnessB L (a + d) i j

theorem tableOK_sound {L : List ℕ} {a b n i j : ℕ} (h : tableOK L a b = true) (han : a ≤ n)
    (hnb : n < b) (hi : 1 ≤ i) (hi32 : i ≤ 32) (ha4 : a ≤ 4096) (hia : a + i ≤ n) (hij : i < j)
    (hj2 : j ≤ 2 * i) (hjn : j ≤ n / 2) (hsq : n ≤ j ^ 2) : witnessB L n i j = true := by
  simp only [tableOK, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  rcases h with h | h
  · omega
  have := h (n - a) (by omega) i (by omega) j (by omega)
  rw [show a + (n - a) = n by omega] at this
  simpa [hi, hi32, hij, hjn, hsq] using this

private def C0 : List ℕ := [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547]

set_option maxHeartbeats 0 in
theorem C0_prime : ∀ p ∈ C0, p.Prime := by
  simp only [C0, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  norm_num

private def C1 : List ℕ := [557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229]

set_option maxHeartbeats 0 in
theorem C1_prime : ∀ p ∈ C1, p.Prime := by
  simp only [C1, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  norm_num

private def C2 : List ℕ := [1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993]

set_option maxHeartbeats 0 in
theorem C2_prime : ∀ p ∈ C2, p.Prime := by
  simp only [C2, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  norm_num

private def C3 : List ℕ := [1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129, 2131, 2137, 2141, 2143, 2153, 2161, 2179, 2203, 2207, 2213, 2221, 2237, 2239, 2243, 2251, 2267, 2269, 2273, 2281, 2287, 2293, 2297, 2309, 2311, 2333, 2339, 2341, 2347, 2351, 2357, 2371, 2377, 2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423, 2437, 2441, 2447, 2459, 2467, 2473, 2477, 2503, 2521, 2531, 2539, 2543, 2549, 2551, 2557, 2579, 2591, 2593, 2609, 2617, 2621, 2633, 2647, 2657, 2659, 2663, 2671, 2677, 2683, 2687, 2689, 2693, 2699, 2707, 2711, 2713, 2719, 2729, 2731, 2741, 2749]

set_option maxHeartbeats 0 in
theorem C3_prime : ∀ p ∈ C3, p.Prime := by
  simp only [C3, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  norm_num

private def C4 : List ℕ := [2753, 2767, 2777, 2789, 2791, 2797, 2801, 2803, 2819, 2833, 2837, 2843, 2851, 2857, 2861, 2879, 2887, 2897, 2903, 2909, 2917, 2927, 2939, 2953, 2957, 2963, 2969, 2971, 2999, 3001, 3011, 3019, 3023, 3037, 3041, 3049, 3061, 3067, 3079, 3083, 3089, 3109, 3119, 3121, 3137, 3163, 3167, 3169, 3181, 3187, 3191, 3203, 3209, 3217, 3221, 3229, 3251, 3253, 3257, 3259, 3271, 3299, 3301, 3307, 3313, 3319, 3323, 3329, 3331, 3343, 3347, 3359, 3361, 3371, 3373, 3389, 3391, 3407, 3413, 3433, 3449, 3457, 3461, 3463, 3467, 3469, 3491, 3499, 3511, 3517, 3527, 3529, 3533, 3539, 3541, 3547, 3557, 3559, 3571, 3581]

set_option maxHeartbeats 0 in
theorem C4_prime : ∀ p ∈ C4, p.Prime := by
  simp only [C4, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  norm_num

private def C5 : List ℕ := [3583, 3593, 3607, 3613, 3617, 3623, 3631, 3637, 3643, 3659, 3671, 3673, 3677, 3691, 3697, 3701, 3709, 3719, 3727, 3733, 3739, 3761, 3767, 3769, 3779, 3793, 3797, 3803, 3821, 3823, 3833, 3847, 3851, 3853, 3863, 3877, 3881, 3889, 3907, 3911, 3917, 3919, 3923, 3929, 3931, 3943, 3947, 3967, 3989, 4001, 4003, 4007, 4013, 4019, 4021, 4027, 4049, 4051, 4057, 4073, 4079, 4091, 4093, 4099, 4111, 4127, 4129, 4133, 4139, 4153, 4157, 4159, 4177, 4297, 4423, 4549, 4679, 4817, 4957, 5101, 5237, 5387, 5531, 5683, 5843, 5987, 6151, 6317, 6481, 6653, 6829, 7001, 7177, 7351, 7541, 7727, 7919, 8117, 8317, 8521]

set_option maxHeartbeats 0 in
theorem C5_prime : ∀ p ∈ C5, p.Prime := by
  simp only [C5, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  norm_num

private def C6 : List ℕ := [8719, 8929, 9137, 9349, 9551, 9769, 9973, 10193, 10429, 10667, 10909, 11149, 11399, 11633, 11887, 12143, 12401, 12659, 12923, 13187, 13463, 13729, 14011, 14293, 14563, 14851, 15149, 15451, 15761, 16073, 16381, 16703, 17029, 17359, 17683, 18013, 18353, 18701, 19051, 19403, 19763, 20129, 20483, 20857, 21227, 21611, 21997, 22381, 22777, 23173, 23567, 23977, 24391, 24809, 25229, 25657, 26083, 26513, 26953, 27397, 27851, 28309, 28771, 29231, 29683, 30161, 30643, 31123, 31607, 32099, 32603, 33113, 33629, 34147, 34673, 35201, 35731, 36269, 36809, 37363, 37907, 38461, 39023, 39581, 40153, 40739, 41299, 41897, 42499, 43103, 43717, 44293, 44917, 45541, 46171, 46811, 47459, 48109, 48767, 49433]

set_option maxHeartbeats 0 in
theorem C6_prime : ∀ p ∈ C6, p.Prime := by
  simp only [C6, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  norm_num

private def C7 : List ℕ := [50101, 50777, 51461, 52153, 52837, 53527, 54217, 54919, 55639, 56359, 57089, 57829, 58573, 59281, 60041, 60793, 61561, 62327, 63113, 63901, 64693, 65497, 66301, 67121, 67943, 68771, 69593, 70439, 71287, 72139, 72997, 73867, 74747, 75629, 76519, 77419, 78317, 79231, 80153, 81083, 82013, 82939, 83873, 84827, 85793, 86753, 87721, 88681, 89671, 90659, 91639, 92647, 93637, 94651, 95651, 96697, 97729, 98779, 99839, 100913, 101987, 103079, 104179, 105277, 106391, 107509, 108637, 109751, 110881, 112031, 113189, 114343, 115513, 116689, 117883, 119083, 120293, 121507, 122719, 123953, 125197, 126443, 127703, 128971, 130241, 131519, 132763, 134059, 135367, 136657, 137983, 139313, 140639, 141991, 143333, 144701, 146077, 147457, 148853, 150247]

set_option maxHeartbeats 0 in
theorem C7_prime : ∀ p ∈ C7, p.Prime := by
  simp only [C7, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  norm_num

private def C8 : List ℕ := [151651, 153073, 154501, 155921, 157363, 158803, 160253, 161729, 163211, 164701, 166189, 167683, 169199, 170711, 172243, 173783, 175333, 176899, 178469, 180053, 181639, 183203, 184777, 186397, 188029, 189671, 191299, 192949, 194609, 196279, 197963, 199657, 201359, 203057, 204781, 206519, 208261, 210011, 211777, 213553, 215329, 217121, 218923, 220721, 222533, 224363, 226201, 228049, 229903, 231779, 233663, 235559, 237467, 239383, 241303, 243239, 245183, 247141, 249107, 251087, 253063, 255053, 257053, 259033, 261061, 263101, 265151, 267203, 269257, 271333, 273367, 275461, 277577, 279689, 281807, 283957, 286103, 288257, 290429, 292601, 294803, 296987, 299213, 301447, 303691, 305947, 308213, 310489, 312779, 315083, 317399, 319699, 322037, 324361, 326707, 329059, 331423, 333803, 336199, 338609]

set_option maxHeartbeats 0 in
theorem C8_prime : ∀ p ∈ C8, p.Prime := by
  simp only [C8, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  norm_num

private def C9 : List ℕ := [341027, 343433, 345881, 348323, 350789, 353263, 355753, 358243, 360749, 363277, 365809, 368363, 370919, 373501, 376081, 378683, 381301, 383923, 386549, 389189, 391847, 394523, 397211, 399913, 402613, 405323, 408049, 410789, 413551, 416291, 419059, 421847, 424639, 427457, 430289, 433123, 435983, 438853, 441737, 444637, 447541, 450451, 453379, 456329, 459293, 462263, 465211, 468199, 471209, 474223, 477259, 480299, 483347, 486407, 489493, 492587, 495701, 498833, 501971, 505129, 508301, 511477, 514669, 517877, 521063, 524287, 527533, 530797, 534073, 537347, 540629, 543929, 547249, 550577, 553933, 557303, 560689, 564089, 567499, 570919, 574309, 577757, 581201, 584677, 588173, 591673, 595183, 598721, 602269, 605809, 609379, 612971, 616579, 620201, 623803, 627449, 631061, 634727, 638371, 642077]

set_option maxHeartbeats 0 in
theorem C9_prime : ∀ p ∈ C9, p.Prime := by
  simp only [C9, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  norm_num

private def C10 : List ℕ := [645787, 649511, 653243, 656993, 660769, 664561, 668347, 672169, 675979, 679829, 683693, 687559, 691451, 695347, 699271, 703211, 707159, 711121, 715087, 719071, 723071, 727079, 731117, 735173, 739241, 743321, 747421, 751529, 755663, 759799, 763957, 768133, 772313, 776521, 780733, 784961, 789181, 793447, 797729, 802027, 806329, 810659, 814991, 819319, 823679, 828071, 832477, 836881, 841307, 845753, 850211, 854683, 859181, 863693, 868211, 872761, 877321, 881899, 886493, 891103, 895729, 900349, 905011, 909683, 914371, 919081, 923789, 928513, 933269, 938033, 942811, 947603, 952423, 957263, 962119, 966991, 971863, 976727, 981637, 986569, 991511, 996461, 1001447, 1006441, 1011443, 1016453, 1021487, 1026547, 1031633, 1036729, 1041841, 1046977, 1052119, 1057291, 1062469, 1067669, 1072867, 1078081, 1083337, 1088611]

set_option maxHeartbeats 0 in
theorem C10_prime : ∀ p ∈ C10, p.Prime := by
  simp only [C10, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  norm_num

private def C11 : List ℕ := [1093901, 1099199, 1104517, 1109851, 1115207, 1120577, 1125953, 1131353, 1136767, 1142201, 1147639, 1153109, 1158607, 1164101, 1169633, 1175173, 1180733, 1186291, 1191847, 1197467, 1203101, 1208741, 1214413, 1220099, 1225787, 1231513, 1237253, 1243013, 1248781, 1254577, 1260383, 1266197, 1272049, 1277911, 1283797, 1289677, 1295563, 1301497, 1307441, 1313383, 1319377, 1325351, 1331383, 1337431, 1343501, 1349533, 1355623, 1361743, 1367881, 1374041, 1380221, 1386419, 1392631, 1398863, 1405109, 1411369, 1417649, 1423957, 1430281, 1436627, 1442989, 1449367, 1455767, 1462189, 1468631, 1475087, 1481551, 1488043, 1494557, 1501081, 1507637, 1514209, 1520801, 1527389, 1534021, 1540661, 1547267, 1553947, 1560653, 1567373, 1574107, 1580861, 1587637, 1594433, 1601239, 1608083, 1614929, 1621793, 1628689, 1635611, 1642549, 1649507, 1656427, 1663397, 1670413, 1677451, 1684489, 1691567, 1698647, 1705757]

set_option maxHeartbeats 0 in
theorem C11_prime : ∀ p ∈ C11, p.Prime := by
  simp only [C11, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  norm_num

private def C12 : List ℕ := [1712891, 1720049, 1727221, 1734401, 1741613, 1748849, 1756093, 1763323, 1770617, 1777933, 1785257, 1792603, 1799969, 1807361, 1814777, 1822217, 1829671, 1837151, 1844641, 1852159, 1859699, 1867259, 1874839, 1882429, 1890041, 1897681, 1905331, 1913003, 1920701, 1928419, 1936159, 1943923, 1951709, 1959487, 1967309, 1975153, 1983019, 1990907, 1998817, 2006707, 2014657, 2022619, 2030591, 2038607, 2046641, 2054687, 2062759, 2070839, 2078963, 2087081, 2095237, 2103407, 2111597, 2119783, 2128031, 2136301, 2144551, 2152861, 2161189, 2169539, 2177911, 2186309, 2194723, 2203163, 2211623, 2220089, 2228591, 2237119, 2245657, 2254223, 2262817, 2271433, 2280073, 2288731, 2297411, 2306107, 2314817, 2323561, 2332333, 2341127, 2349937, 2358751, 2367601, 2376469, 2385349, 2394257, 2403173, 2412143, 2421137, 2430149, 2439181, 2448241, 2457319, 2466407, 2475509, 2484653, 2493817, 2503001, 2512219, 2521451]

set_option maxHeartbeats 0 in
theorem C12_prime : ∀ p ∈ C12, p.Prime := by
  simp only [C12, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  norm_num

private def C13 : List ℕ := [2530709, 2539981, 2549279, 2558609, 2567963, 2577329, 2586721, 2596133, 2605543, 2614999, 2624483, 2633987, 2643523, 2653081, 2662661, 2672249, 2681873, 2691523, 2701183, 2710867, 2720579, 2730271, 2740039, 2749823, 2759621, 2769457, 2779303, 2789177, 2799073, 2808997, 2818939, 2828897, 2838889, 2848913, 2858959, 2869001, 2879087, 2889181, 2899321, 2909461, 2919647, 2929859, 2940097, 2950307, 2960563, 2970857, 2981189, 2991523, 3001883, 3012283, 3022697, 3033101, 3043577, 3054059, 3064577, 3075119, 3085673, 3096257, 3106877, 3117523, 3128173, 3138853, 3149563, 3160307, 3171071, 3181861, 3192677, 3203507, 3214373, 3225259, 3236173, 3247109, 3258053, 3269039, 3280037, 3291073, 3302129, 3313213, 3324323, 3335413, 3346559, 3357719, 3368923, 3380141, 3391393, 3402677, 3413983, 3425297, 3436651, 3448033, 3459437, 3470867, 3482293, 3493781, 3505277, 3516811, 3528373, 3539959, 3551573, 3563191]

set_option maxHeartbeats 0 in
theorem C13_prime : ∀ p ∈ C13, p.Prime := by
  simp only [C13, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  norm_num

private def C14 : List ℕ := [3574853, 3586543, 3598253, 3609973, 3621733, 3633499, 3645307, 3657131, 3668999, 3680893, 3692807, 3704749, 3716719, 3728717, 3740707, 3752741, 3764807, 3776891, 3789013, 3801163, 3813323, 3825511, 3837739, 3849977, 3862253, 3874561, 3886889, 3899243, 3911627, 3924029, 3936463, 3948911, 3961393, 3973877, 3986413, 3998983, 4011559, 4024183, 4036801, 4049471, 4062161, 4074871, 4087627, 4100407, 4113211, 4126043, 4138877, 4151717, 4164631, 4177573, 4190533, 4203527, 4216523, 4229573, 4242619, 4255697, 4268813, 4281971, 4295153, 4308341, 4321529, 4334791, 4348063, 4361381, 4374701, 4388071, 4401457, 4414867, 4428323, 4441793, 4455301, 4468817, 4482349, 4495921, 4509503, 4523149, 4536817, 4550501, 4564207, 4577959, 4591739, 4605553, 4619357, 4633219, 4647113, 4661029, 4674973, 4688951, 4702939, 4716961, 4731011, 4745099, 4759217, 4773359, 4787533, 4801729, 4815931, 4830167, 4844443, 4858751]

set_option maxHeartbeats 0 in
theorem C14_prime : ∀ p ∈ C14, p.Prime := by
  simp only [C14, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  norm_num

private def C15 : List ℕ := [4873091, 4887437, 4901807, 4916221, 4930649, 4945123, 4959593, 4974133, 4988699, 5003267, 5017889, 5032543, 5047213, 5061919, 5076637, 5091407, 5106203, 5121007, 5135839, 5150723, 5165621, 5180537, 5195501, 5210497, 5225509, 5240551, 5255629, 5270737, 5285881, 5301053, 5316253, 5331479, 5346727, 5361997, 5377313, 5392657, 5408021, 5423401, 5438831, 5454257, 5469749, 5485261, 5500811, 5516281, 5531887, 5547511, 5563163, 5578861, 5594527, 5610277, 5626051, 5641861, 5657699, 5673557, 5689457, 5705341, 5721281, 5737271, 5753291, 5769329, 5785411, 5801519, 5817653, 5833819, 5849993, 5866213, 5882449, 5898733, 5915057, 5931391, 5947771, 5964181, 5980619, 5997091, 6013591, 6030119, 6046669, 6063263, 6079883, 6096521, 6113207, 6129919, 6146663, 6163441, 6180241, 6197077, 6213947, 6230831, 6247739, 6264689, 6281669, 6298667, 6315713, 6332771, 6349879, 6367019, 6384193, 6401399, 6418583, 6435841]

set_option maxHeartbeats 0 in
theorem C15_prime : ∀ p ∈ C15, p.Prime := by
  simp only [C15, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  norm_num

private def C16 : List ℕ := [6453137, 6470467, 6487813, 6505199, 6522601, 6540029, 6557513, 6575029, 6592571, 6610151, 6627757, 6645391, 6663043, 6680743, 6698477, 6716221, 6734017, 6751847, 6769703, 6787589, 6805507, 6823463, 6841451, 6859471, 6877513, 6895583, 6913693, 6931831, 6949993, 6968183, 6986423, 7004681, 7022971, 7041271, 7059631, 7078009, 7096421, 7114883, 7133363, 7151891, 7170451, 7189037, 7207661, 7226281, 7244959, 7263679, 7282423, 7301209, 7320023, 7338871, 7357747, 7376659, 7395607, 7414573, 7433549, 7452587, 7471649, 7490759, 7509851, 7529017, 7548217, 7567447, 7586699, 7605971, 7625309, 7644653, 7664053, 7683479, 7702913, 7722409, 7741933, 7761499, 7781057, 7800649, 7820303, 7839961, 7859641, 7879393, 7899179, 7919003, 7938859, 7958749, 7978679, 7998643, 8018639, 8038663, 8058707, 8078767, 8098897, 8119057, 8139253, 8159483, 8179729, 8200013, 8220341, 8240681, 8261041, 8281463, 8301911, 8322409]

set_option maxHeartbeats 0 in
theorem C16_prime : ∀ p ∈ C16, p.Prime := by
  simp only [C16, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  norm_num

private def C17 : List ℕ := [8342941, 8363483, 8384083, 8404717, 8425331, 8446019, 8466719, 8487421, 8508217, 8529049, 8549921, 8570827, 8591747, 8612713, 8633719, 8654761, 8675833, 8696939, 8718043, 8739209, 8760421, 8781659, 8802931, 8824247, 8845597, 8866967, 8888381, 8909821, 8931289, 8952799, 8974279, 8995871, 9017479, 9039119, 9060809, 9082537, 9104281, 9126077, 9147913, 9169763, 9191659, 9213587, 9235561, 9257557, 9279601, 9301681, 9323773, 9345923, 9368081, 9390299, 9412553, 9434833, 9457127, 9479467, 9501851, 9524279, 9546739, 9569233, 9591767, 9614261, 9636829, 9659453, 9682111, 9704819, 9727547, 9750329, 9773149, 9795979, 9818867, 9841789, 9864749, 9887747, 9910759, 9933811, 9956911, 9980053, 10003223]

set_option maxHeartbeats 0 in
theorem C17_prime : ∀ p ∈ C17, p.Prime := by
  simp only [C17, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  norm_num

private def rest : List ℕ := C0 ++ C1 ++ C2 ++ C3 ++ C4 ++ C5 ++ C6 ++ C7 ++ C8 ++ C9 ++ C10 ++ C11 ++ C12 ++ C13 ++ C14 ++ C15 ++ C16 ++ C17

private def chain : List ℕ := 2 :: rest

theorem rest_prime : ∀ p ∈ rest, p.Prime := List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨C0_prime, C1_prime⟩, C2_prime⟩, C3_prime⟩, C4_prime⟩, C5_prime⟩, C6_prime⟩, C7_prime⟩, C8_prime⟩, C9_prime⟩, C10_prime⟩, C11_prime⟩, C12_prime⟩, C13_prime⟩, C14_prime⟩, C15_prime⟩, C16_prime⟩, C17_prime⟩

theorem chain_prime : ∀ p ∈ chain, p.Prime := List.forall_mem_cons.2 ⟨Nat.prime_two, rest_prime⟩

theorem rest_last : 10003223 ∈ rest := List.mem_append.2 (Or.inr (by simp [C17]))

theorem chain_ok : pairsAll gapOK chain = true := by decide +kernel

theorem table_ok : pairsAll (tableOK chain) chain = true := by decide +kernel


/-- **Erdős 699 for `j ≤ 2i`, all `n`, whenever `8 i³ < 10003223²`** (so every `i ≤ 23212`). -/
theorem erdos699_of_le_two_mul (n i j : ℕ) (hi : 1 ≤ i) (hij : i < j) (hjn : j ≤ n / 2)
    (hc : j ≤ 2 * i) (hI : 8 * i ^ 3 < 10003223 ^ 2) :
    ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j) := by
  by_contra hcon
  have hcon' : ∀ p : ℕ, p.Prime → i ≤ p → ¬ p ∣ Nat.gcd (n.choose i) (n.choose j) :=
    fun p hp hip hd => hcon ⟨p, hp, hip, hd⟩
  have hfalse : ∀ {q : ℕ}, q.Prime → q ≤ n → n < q + i → False := by
    intro q hq hqn hw
    obtain ⟨p, hp, hip, hd⟩ := window hi hij hjn hq hqn hw
    exact hcon' p hp hip hd
  obtain ⟨c, hc2, hcpi, hpow⟩ := counting hi hij hjn hcon'
  have hn0 : 0 < n := by omega
  have hsq := sq_bound hn0 hi hc2 hpow
  have hj3 : j ^ 3 ≤ 8 * i ^ 3 := by
    calc j ^ 3 ≤ (2 * i) ^ 3 := Nat.pow_le_pow_left hc 3
      _ = 8 * i ^ 3 := by ring
  by_cases h33 : 33 ≤ i
  · have h3c : 3 * c ≤ i := le_trans (Nat.mul_le_mul_left 3 hcpi) (prime_bound h33)
    have hcube := cube_bound hn0 hi h3c hpow
    have hnX : n < 10003223 := by
      have : n ^ 2 < 10003223 ^ 2 := lt_of_le_of_lt (le_trans hcube hj3) hI
      exact (Nat.pow_lt_pow_iff_left (by norm_num)).1 this
    obtain ⟨a, ha, b, han, hnb, hab⟩ := cover gapOK n rest 2 chain_ok (by omega)
      ⟨10003223, rest_last, hnX⟩
    have hap := chain_prime a ha
    by_cases hw : n < a + i
    · exact hfalse hap han hw
    · simp only [gapOK, Bool.or_eq_true, decide_eq_true_eq] at hab
      rcases hab with hg | hg
      · omega
      · have hig : i ≤ b - a - 1 := by omega
        have h1 : n ^ 2 ≤ 8 * (b - a - 1) ^ 3 :=
          le_trans (le_trans hcube hj3) (Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left hig 3))
        have h2 : a ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left han 2
        exact absurd (lt_of_le_of_lt h1 (lt_of_lt_of_le hg h2)) (lt_irrefl _)
  · have hi32 : i ≤ 32 := by omega
    have hj64 : j ≤ 64 := by omega
    have hn4096 : n ≤ 4096 :=
      le_trans hsq (le_trans (Nat.pow_le_pow_left hj64 2) (by norm_num))
    obtain ⟨a, ha, b, han, hnb, hab⟩ := cover (tableOK chain) n rest 2 table_ok (by omega)
      ⟨10003223, rest_last, by omega⟩
    have hap := chain_prime a ha
    by_cases hw : n < a + i
    · exact hfalse hap han hw
    · have hwit := tableOK_sound hab han hnb hi hi32 (by omega) (by omega) hij hc hjn hsq
      obtain ⟨p, hp, hip, hd⟩ := witnessB_sound chain_prime (by omega) (by omega) hwit
      exact hcon' p hp hip hd

/-- Erdős 699 for `5j ≤ 8i` (j ≤ 1.6 i), all `n`, whenever `8 i³ < 10003223²`. -/
theorem erdos699_of_le_8_5 (n i j : ℕ) (hi : 1 ≤ i) (hij : i < j) (hjn : j ≤ n / 2)
    (hc : 5 * j ≤ 8 * i) (hI : 8 * i ^ 3 < 10003223 ^ 2) :
    ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j) :=
  erdos699_of_le_two_mul n i j hi hij hjn (by omega) hI

/-- Erdős 699 for `4j ≤ 7i` (j ≤ 1.75 i), all `n`, whenever `8 i³ < 10003223²`. -/
theorem erdos699_of_le_7_4 (n i j : ℕ) (hi : 1 ≤ i) (hij : i < j) (hjn : j ≤ n / 2)
    (hc : 4 * j ≤ 7 * i) (hI : 8 * i ^ 3 < 10003223 ^ 2) :
    ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j) :=
  erdos699_of_le_two_mul n i j hi hij hjn (by omega) hI

end E699Two


/-! ## Part 2. Nagura-type prime windows, copied verbatim (up to `private` on definitions) from
`proofs/OeisA110835.conjecture.R2.H1.lean` on main, by @TheLittleOne1234. Used here: `Nagura.nagura_7`
(a prime in `(x, 8x/7]` for every `x ≥ 33`). -/

section NaguraPart

-- Step OeisA110835.conjecture.R2.H1: for 1 ≤ m ≤ 7 and m < n there is a prime in [n m, n (m + 1)].
-- Proof: a prime in (x, 8x/7] for every x ≥ 33, from explicit Chebyshev-type bounds on ψ
-- (weights on divisors of 420, one bootstrap round; Nagura 1952 and the 7/6 case are proved on
-- the way), a chain of 138 primes below 1.6·10^9, and decide tables for small windows.

/-!
# Nagura's theorem (1952): for every natural `x ≥ 25` there is a prime `p` with `x < p ≤ 6x/5`.

Proof route: Chebyshev's identity `log N! = ∑_{n ≤ N} Λ(n) ⌊N/n⌋`, Chebyshev's weights
`1, -1/2, -1/3, -1/5, +1/30`, and one bootstrap step (the weight is also `1` on `[7, 10)`),
which improves Chebyshev's upper constant `6A/5` to `(1026/875) A < 6A/5`.
-/

open Real Finset ArithmeticFunction

namespace Nagura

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

end Nagura

namespace Nagura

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

end Nagura

namespace Nagura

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

end Nagura

namespace Nagura

end Nagura

/-! ## Generic Chebyshev-type weight systems (for intervals `(x, (1+1/k) x]` with `k > 5`) -/

namespace Nagura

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

end Nagura

namespace Nagura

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

end Nagura

/-! ## Interval `(x, 7x/6]`: one bootstrap round with weights on divisors of 210 -/

namespace Nagura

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

end Nagura

namespace Nagura

theorem A_ge' : (92129 / 100000 : ℝ) ≤ A := by
  unfold A; linarith [log2_lo', log3_lo, log5_lo]

theorem one_le_sqrt_nat (N : ℕ) (hN : 1 ≤ N) : 1 ≤ Real.sqrt N :=
  Real.one_le_sqrt.mpr (by exact_mod_cast hN)

theorem floor_le (N d : ℕ) : ((N / d : ℕ) : ℝ) ≤ (N : ℝ) / d := Nat.cast_div_le

end Nagura

namespace Nagura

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

end Nagura

/-! ## Interval `(x, 8x/7]` (tag 7): one bootstrap round, weights on divisors of 420 -/

namespace Nagura

theorem log_20 : Real.log 20 = Real.log 2 + Real.log 2 + Real.log 5 := by
  rw [show (20 : ℝ) = 2 * 2 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num)]

theorem log_420 : Real.log 420 = Real.log 2 + Real.log 2 + Real.log 3 + Real.log 5 + Real.log 7 := by
  rw [show (420 : ℝ) = 2 * 2 * 3 * 5 * 7 by norm_num, Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num)]

private def WU7 : Weights := [(1, 1), (2, -1), (3, -1), (5, -1), (7, -1), (10, 1), (14, 1), (20, -1), (21, 1), (30, 1), (42, -1), (420, -1)]
private def WL7 : Weights := [(1, 3), (2, -3), (3, -3), (5, -3), (6, 2), (7, -3), (10, 1), (14, 1), (21, 1), (35, 1), (42, -1), (70, -2), (105, -1), (210, 2)]
private def RU7a : Runs := [(1, 6, 1)]
private def RU7 : Runs := [(1, 6, 1), (13, 15, 1), (29, 35, 1), (31, 36, 1)]
private def RL7 : Runs := [(1, 13, 2), (6, 11, 1), (14, 17, 2), (15, 17, 1), (15, 19, 2), (20, 23, 1), (20, 40, 1), (24, 29, 1)]

theorem WU7_pos : ∀ p ∈ WU7, 1 ≤ p.1 := by decide
theorem WU7_pos0 : ∀ p ∈ WU7, 0 < p.1 := by decide
theorem WU7_dvd : ∀ p ∈ WU7, p.1 ∣ 420 := by decide
set_option maxRecDepth 100000 in
theorem WU7_mean : fW WU7 420 = 0 := by decide

theorem WL7_pos : ∀ p ∈ WL7, 1 ≤ p.1 := by decide
theorem WL7_pos0 : ∀ p ∈ WL7, 0 < p.1 := by decide
theorem WL7_dvd : ∀ p ∈ WL7, p.1 ∣ 420 := by decide
set_option maxRecDepth 100000 in
theorem WL7_mean : fW WL7 420 = 0 := by decide

theorem RU7a_ok : ∀ r ∈ RU7a, 1 ≤ r.1 ∧ r.1 ≤ r.2.1 := by decide

theorem RU7_ok : ∀ r ∈ RU7, 1 ≤ r.1 ∧ r.1 ≤ r.2.1 := by decide

theorem RL7_ok : ∀ r ∈ RL7, 1 ≤ r.1 ∧ r.1 ≤ r.2.1 := by decide

set_option maxRecDepth 100000 in
theorem ptU7a : ∀ k, 1 ≤ k → hR RU7a k ≤ fW WU7 k :=
  upper_pt WU7 RU7a 420 6 (by norm_num) WU7_dvd WU7_mean (by decide) (by decide) (by decide)

set_option maxRecDepth 100000 in
theorem ptU7 : ∀ k, 1 ≤ k → hR RU7 k ≤ fW WU7 k :=
  upper_pt WU7 RU7 420 36 (by norm_num) WU7_dvd WU7_mean (by decide) (by decide) (by decide)

set_option maxRecDepth 100000 in
theorem ptL7 : ∀ k, 1 ≤ k → fW WL7 k + hR RL7 k ≤ 5 :=
  lower_pt WL7 RL7 5 420 40 (by norm_num) WL7_dvd WL7_mean (by decide) (by decide) (by decide)

theorem absW_WU7 : absW WU7 = 12 := by simp [absW, WU7]; norm_num
theorem absW_WL7 : absW WL7 = 27 := by simp [absW, WL7]; norm_num

theorem KW_WU7_le : KW WU7 ≤ ((8887 : ℝ) / 10000) := by
  simp only [KW, WU7]
  push_cast
  simp only [Real.log_one, log_6, log_10, log_14, log_20, log_21, log_30, log_35, log_42, log_70, log_105, log_210, log_420]
  linarith [log2_lo', log2_hi', log3_lo, log3_hi, log5_lo, log5_hi, log7_lo, log7_hi]

theorem KW_WL7_ge : ((1439579 : ℝ) / 500000) ≤ KW WL7 := by
  simp only [KW, WL7]
  push_cast
  simp only [Real.log_one, log_6, log_10, log_14, log_20, log_21, log_30, log_35, log_42, log_70, log_105, log_210, log_420]
  linarith [log2_lo', log2_hi', log3_lo, log3_hi, log5_lo, log5_hi, log7_lo, log7_hi]

set_option maxHeartbeats 4000000 in
theorem S_le_U0_7 (N : ℕ) : S N ≤ ((21329 : ℝ) / 20000) * N + 37 * Real.sqrt N := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [S]
  have hs := upper_struct WU7 RU7a WU7_pos0 RU7a_ok ptU7a N
  simp only [SR, RU7a, Nat.div_one, Nat.cast_one, one_mul, add_zero] at hs
  have hc := (CW_bounds WU7 420 (by norm_num) WU7_dvd WU7_pos WU7_mean N hN).2
  rw [absW_WU7] at hc
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hK := mul_le_mul_of_nonneg_right KW_WU7_le hN0
  have ih6 := ih (N / 6) (Nat.div_lt_self hN (by norm_num))
  have m6 : ((N / 6 : ℕ) : ℝ) ≤ (N : ℝ) / 6 := by
    have := floor_le N 6; push_cast at this; exact this
  have q6 : Real.sqrt ((N / 6 : ℕ) : ℝ) ≤ ((1021 : ℝ) / 2500) * Real.sqrt N :=
    sqrt_le_mul _ _ _ (by norm_num) (by nlinarith)
  have hlog := log_le_sqrt' N hN
  have hs1 := one_le_sqrt_nat N hN
  push_cast at hc hK ⊢
  linarith

set_option maxHeartbeats 8000000 in
theorem S_ge_L1_7 (N : ℕ) : ((11699 : ℝ) / 12500) * N - 66 * Real.sqrt N ≤ S N := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [S]
  have hs := lower_struct WL7 RL7 5 WL7_pos0 RL7_ok ptL7 N
  simp only [SR, RL7, Nat.div_one, add_zero] at hs
  have hc := (CW_bounds WL7 420 (by norm_num) WL7_dvd WL7_pos WL7_mean N hN).1
  rw [absW_WL7] at hc
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hK := mul_le_mul_of_nonneg_right KW_WL7_ge hN0
  have i6 := S_ge (N / 6)
  have a6 : ((92129 : ℝ) / 100000) * ((N / 6 : ℕ) : ℝ) ≤ A * ((N / 6 : ℕ) : ℝ) :=
    mul_le_mul_of_nonneg_right A_ge' (Nat.cast_nonneg _)
  have i14 := S_ge (N / 14)
  have a14 : ((92129 : ℝ) / 100000) * ((N / 14 : ℕ) : ℝ) ≤ A * ((N / 14 : ℕ) : ℝ) :=
    mul_le_mul_of_nonneg_right A_ge' (Nat.cast_nonneg _)
  have i15 := S_ge (N / 15)
  have a15 : ((92129 : ℝ) / 100000) * ((N / 15 : ℕ) : ℝ) ≤ A * ((N / 15 : ℕ) : ℝ) :=
    mul_le_mul_of_nonneg_right A_ge' (Nat.cast_nonneg _)
  have i20 := S_ge (N / 20)
  have a20 : ((92129 : ℝ) / 100000) * ((N / 20 : ℕ) : ℝ) ≤ A * ((N / 20 : ℕ) : ℝ) :=
    mul_le_mul_of_nonneg_right A_ge' (Nat.cast_nonneg _)
  have i24 := S_ge (N / 24)
  have a24 : ((92129 : ℝ) / 100000) * ((N / 24 : ℕ) : ℝ) ≤ A * ((N / 24 : ℕ) : ℝ) :=
    mul_le_mul_of_nonneg_right A_ge' (Nat.cast_nonneg _)
  have u11 := S_le_U0_7 (N / 11)
  have u13 := S_le_U0_7 (N / 13)
  have u17 := S_le_U0_7 (N / 17)
  have u19 := S_le_U0_7 (N / 19)
  have u23 := S_le_U0_7 (N / 23)
  have u29 := S_le_U0_7 (N / 29)
  have u40 := S_le_U0_7 (N / 40)
  have m6 : ((N / 6 : ℕ) : ℝ) ≤ (N : ℝ) / 6 := by
    have := floor_le N 6; push_cast at this; exact this
  have q6 : Real.sqrt ((N / 6 : ℕ) : ℝ) ≤ ((1021 : ℝ) / 2500) * Real.sqrt N :=
    sqrt_le_mul _ _ _ (by norm_num) (by nlinarith)
  have m11 : ((N / 11 : ℕ) : ℝ) ≤ (N : ℝ) / 11 := by
    have := floor_le N 11; push_cast at this; exact this
  have q11 : Real.sqrt ((N / 11 : ℕ) : ℝ) ≤ ((3017 : ℝ) / 10000) * Real.sqrt N :=
    sqrt_le_mul _ _ _ (by norm_num) (by nlinarith)
  have m13 : ((N / 13 : ℕ) : ℝ) ≤ (N : ℝ) / 13 := by
    have := floor_le N 13; push_cast at this; exact this
  have q13 : Real.sqrt ((N / 13 : ℕ) : ℝ) ≤ ((111 : ℝ) / 400) * Real.sqrt N :=
    sqrt_le_mul _ _ _ (by norm_num) (by nlinarith)
  have m14 : ((N / 14 : ℕ) : ℝ) ≤ (N : ℝ) / 14 := by
    have := floor_le N 14; push_cast at this; exact this
  have q14 : Real.sqrt ((N / 14 : ℕ) : ℝ) ≤ ((1337 : ℝ) / 5000) * Real.sqrt N :=
    sqrt_le_mul _ _ _ (by norm_num) (by nlinarith)
  have m15 : ((N / 15 : ℕ) : ℝ) ≤ (N : ℝ) / 15 := by
    have := floor_le N 15; push_cast at this; exact this
  have q15 : Real.sqrt ((N / 15 : ℕ) : ℝ) ≤ ((2583 : ℝ) / 10000) * Real.sqrt N :=
    sqrt_le_mul _ _ _ (by norm_num) (by nlinarith)
  have m17 : ((N / 17 : ℕ) : ℝ) ≤ (N : ℝ) / 17 := by
    have := floor_le N 17; push_cast at this; exact this
  have q17 : Real.sqrt ((N / 17 : ℕ) : ℝ) ≤ ((2427 : ℝ) / 10000) * Real.sqrt N :=
    sqrt_le_mul _ _ _ (by norm_num) (by nlinarith)
  have m19 : ((N / 19 : ℕ) : ℝ) ≤ (N : ℝ) / 19 := by
    have := floor_le N 19; push_cast at this; exact this
  have q19 : Real.sqrt ((N / 19 : ℕ) : ℝ) ≤ ((287 : ℝ) / 1250) * Real.sqrt N :=
    sqrt_le_mul _ _ _ (by norm_num) (by nlinarith)
  have m20 : ((N / 20 : ℕ) : ℝ) ≤ (N : ℝ) / 20 := by
    have := floor_le N 20; push_cast at this; exact this
  have q20 : Real.sqrt ((N / 20 : ℕ) : ℝ) ≤ ((1119 : ℝ) / 5000) * Real.sqrt N :=
    sqrt_le_mul _ _ _ (by norm_num) (by nlinarith)
  have m23 : ((N / 23 : ℕ) : ℝ) ≤ (N : ℝ) / 23 := by
    have := floor_le N 23; push_cast at this; exact this
  have q23 : Real.sqrt ((N / 23 : ℕ) : ℝ) ≤ ((2087 : ℝ) / 10000) * Real.sqrt N :=
    sqrt_le_mul _ _ _ (by norm_num) (by nlinarith)
  have m24 : ((N / 24 : ℕ) : ℝ) ≤ (N : ℝ) / 24 := by
    have := floor_le N 24; push_cast at this; exact this
  have q24 : Real.sqrt ((N / 24 : ℕ) : ℝ) ≤ ((2043 : ℝ) / 10000) * Real.sqrt N :=
    sqrt_le_mul _ _ _ (by norm_num) (by nlinarith)
  have m29 : ((N / 29 : ℕ) : ℝ) ≤ (N : ℝ) / 29 := by
    have := floor_le N 29; push_cast at this; exact this
  have q29 : Real.sqrt ((N / 29 : ℕ) : ℝ) ≤ ((929 : ℝ) / 5000) * Real.sqrt N :=
    sqrt_le_mul _ _ _ (by norm_num) (by nlinarith)
  have m40 : ((N / 40 : ℕ) : ℝ) ≤ (N : ℝ) / 40 := by
    have := floor_le N 40; push_cast at this; exact this
  have q40 : Real.sqrt ((N / 40 : ℕ) : ℝ) ≤ ((1583 : ℝ) / 10000) * Real.sqrt N :=
    sqrt_le_mul _ _ _ (by norm_num) (by nlinarith)
  have g6 : (N : ℝ) / 6 - 1 < ((N / 6 : ℕ) : ℝ) := by
    have := cast_div_gt N 6; push_cast at this; exact this
  have l6 : Real.log ((N / 6 : ℕ) : ℝ) ≤ Real.log N := log_nat_mono (Nat.div_le_self N 6)
  have g14 : (N : ℝ) / 14 - 1 < ((N / 14 : ℕ) : ℝ) := by
    have := cast_div_gt N 14; push_cast at this; exact this
  have l14 : Real.log ((N / 14 : ℕ) : ℝ) ≤ Real.log N := log_nat_mono (Nat.div_le_self N 14)
  have g15 : (N : ℝ) / 15 - 1 < ((N / 15 : ℕ) : ℝ) := by
    have := cast_div_gt N 15; push_cast at this; exact this
  have l15 : Real.log ((N / 15 : ℕ) : ℝ) ≤ Real.log N := log_nat_mono (Nat.div_le_self N 15)
  have g20 : (N : ℝ) / 20 - 1 < ((N / 20 : ℕ) : ℝ) := by
    have := cast_div_gt N 20; push_cast at this; exact this
  have l20 : Real.log ((N / 20 : ℕ) : ℝ) ≤ Real.log N := log_nat_mono (Nat.div_le_self N 20)
  have g24 : (N : ℝ) / 24 - 1 < ((N / 24 : ℕ) : ℝ) := by
    have := cast_div_gt N 24; push_cast at this; exact this
  have l24 : Real.log ((N / 24 : ℕ) : ℝ) ≤ Real.log N := log_nat_mono (Nat.div_le_self N 24)
  have hlog := log_le_sqrt' N hN
  have hs1 := one_le_sqrt_nat N hN
  push_cast at hs hc hK ⊢
  linarith

set_option maxHeartbeats 8000000 in
theorem S_le_U1_7 (N : ℕ) : S N ≤ ((106253 : ℝ) / 100000) * N + 150 * Real.sqrt N := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [S]
  have hs := upper_struct WU7 RU7 WU7_pos0 RU7_ok ptU7 N
  simp only [SR, RU7, Nat.div_one, Nat.cast_one, one_mul, add_zero] at hs
  have hc := (CW_bounds WU7 420 (by norm_num) WU7_dvd WU7_pos WU7_mean N hN).2
  rw [absW_WU7] at hc
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hK := mul_le_mul_of_nonneg_right KW_WU7_le hN0
  have ih6 := ih (N / 6) (Nat.div_lt_self hN (by norm_num))
  have i13 := S_ge_L1_7 (N / 13)
  have u15 := S_le_U0_7 (N / 15)
  have i29 := S_ge_L1_7 (N / 29)
  have u35 := S_le_U0_7 (N / 35)
  have i31 := S_ge_L1_7 (N / 31)
  have u36 := S_le_U0_7 (N / 36)
  have m6 : ((N / 6 : ℕ) : ℝ) ≤ (N : ℝ) / 6 := by
    have := floor_le N 6; push_cast at this; exact this
  have q6 : Real.sqrt ((N / 6 : ℕ) : ℝ) ≤ ((1021 : ℝ) / 2500) * Real.sqrt N :=
    sqrt_le_mul _ _ _ (by norm_num) (by nlinarith)
  have m13 : ((N / 13 : ℕ) : ℝ) ≤ (N : ℝ) / 13 := by
    have := floor_le N 13; push_cast at this; exact this
  have q13 : Real.sqrt ((N / 13 : ℕ) : ℝ) ≤ ((111 : ℝ) / 400) * Real.sqrt N :=
    sqrt_le_mul _ _ _ (by norm_num) (by nlinarith)
  have m15 : ((N / 15 : ℕ) : ℝ) ≤ (N : ℝ) / 15 := by
    have := floor_le N 15; push_cast at this; exact this
  have q15 : Real.sqrt ((N / 15 : ℕ) : ℝ) ≤ ((2583 : ℝ) / 10000) * Real.sqrt N :=
    sqrt_le_mul _ _ _ (by norm_num) (by nlinarith)
  have m29 : ((N / 29 : ℕ) : ℝ) ≤ (N : ℝ) / 29 := by
    have := floor_le N 29; push_cast at this; exact this
  have q29 : Real.sqrt ((N / 29 : ℕ) : ℝ) ≤ ((929 : ℝ) / 5000) * Real.sqrt N :=
    sqrt_le_mul _ _ _ (by norm_num) (by nlinarith)
  have m31 : ((N / 31 : ℕ) : ℝ) ≤ (N : ℝ) / 31 := by
    have := floor_le N 31; push_cast at this; exact this
  have q31 : Real.sqrt ((N / 31 : ℕ) : ℝ) ≤ ((899 : ℝ) / 5000) * Real.sqrt N :=
    sqrt_le_mul _ _ _ (by norm_num) (by nlinarith)
  have m35 : ((N / 35 : ℕ) : ℝ) ≤ (N : ℝ) / 35 := by
    have := floor_le N 35; push_cast at this; exact this
  have q35 : Real.sqrt ((N / 35 : ℕ) : ℝ) ≤ ((423 : ℝ) / 2500) * Real.sqrt N :=
    sqrt_le_mul _ _ _ (by norm_num) (by nlinarith)
  have m36 : ((N / 36 : ℕ) : ℝ) ≤ (N : ℝ) / 36 := by
    have := floor_le N 36; push_cast at this; exact this
  have q36 : Real.sqrt ((N / 36 : ℕ) : ℝ) ≤ ((417 : ℝ) / 2500) * Real.sqrt N :=
    sqrt_le_mul _ _ _ (by norm_num) (by nlinarith)
  have g13 : (N : ℝ) / 13 - 1 < ((N / 13 : ℕ) : ℝ) := by
    have := cast_div_gt N 13; push_cast at this; exact this
  have l13 : Real.log ((N / 13 : ℕ) : ℝ) ≤ Real.log N := log_nat_mono (Nat.div_le_self N 13)
  have g29 : (N : ℝ) / 29 - 1 < ((N / 29 : ℕ) : ℝ) := by
    have := cast_div_gt N 29; push_cast at this; exact this
  have l29 : Real.log ((N / 29 : ℕ) : ℝ) ≤ Real.log N := log_nat_mono (Nat.div_le_self N 29)
  have g31 : (N : ℝ) / 31 - 1 < ((N / 31 : ℕ) : ℝ) := by
    have := cast_div_gt N 31; push_cast at this; exact this
  have l31 : Real.log ((N / 31 : ℕ) : ℝ) ≤ Real.log N := log_nat_mono (Nat.div_le_self N 31)
  have hlog := log_le_sqrt' N hN
  have hs1 := one_le_sqrt_nat N hN
  push_cast at hs hc hK ⊢
  linarith

set_option maxHeartbeats 4000000 in
theorem nagura_7_large (N : ℕ) (hN : 1600000000 ≤ N) : ∃ p, p.Prime ∧ N < p ∧ 7 * p ≤ 8 * N := by
  by_contra hcon
  push_neg at hcon
  set M := 8 * N / 7 with hMdef
  have hNM : N ≤ M := by omega
  have hth : Chebyshev.theta M = Chebyshev.theta N :=
    theta_eq_of_no_prime N M hNM (fun p hp hlt => by have := hcon p hp hlt; omega)
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast (show 1 ≤ M by omega)
  have h1 := Chebyshev.psi_sub_theta_le hM1
  have h2 := Chebyshev.theta_le_psi (N : ℝ)
  rw [psi_nat] at h1 h2
  have hL := S_ge_L1_7 M
  have hU := S_le_U1_7 N
  have hN0 : (1600000000 : ℝ) ≤ N := by exact_mod_cast hN
  set s := Real.sqrt (N : ℝ) with hs
  have hsN : (N : ℝ) = s ^ 2 := (Real.sq_sqrt (by linarith)).symm
  have hs4 : (40000 : ℝ) ≤ s := by
    rw [hs]; exact Real.le_sqrt_of_sq_le (by norm_num; linarith)
  have hMle : (M : ℝ) ≤ 8 / 7 * N := by
    have : 7 * M ≤ 8 * N := by omega
    have : (7 : ℝ) * M ≤ 8 * N := by exact_mod_cast this
    linarith
  have hMge : (8 * N - 6 : ℝ) / 7 ≤ M := by
    have : 8 * N ≤ 7 * M + 6 := by omega
    have : (8 : ℝ) * N ≤ 7 * M + 6 := by exact_mod_cast this
    linarith
  have hsqM : Real.sqrt (M : ℝ) ≤ ((2673 : ℝ) / 2500) * s :=
    sqrt_le_mul _ _ _ (by norm_num) (by nlinarith)
  have hlogM2 : Real.log M ≤ Real.log 2 + Real.log N := by
    have : M ≤ 2 * N := by omega
    have h := log_nat_mono this
    push_cast at h
    rwa [Real.log_mul (by norm_num) (by positivity)] at h
  have hspos : 0 < s := by linarith
  have hlogN : Real.log N = 2 * Real.log s := by
    rw [hsN, Real.log_pow]; push_cast; ring
  have hlogs0 : Real.log 40000 ≤ 6 * Real.log 2 + 4 * Real.log 5 := by
    rw [show (40000 : ℝ) = 2 ^ 6 * 5 ^ 4 by norm_num, Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow]; push_cast; linarith
  have hlogs : Real.log s ≤ Real.log 40000 + (s / 40000 - 1) := by
    have h := Real.log_le_sub_one_of_pos (show 0 < s / 40000 by positivity)
    rw [Real.log_div hspos.ne' (by norm_num)] at h
    linarith
  have hlogMb : Real.log M ≤ ((199 : ℝ) / 10) + s / 20000 := by
    linarith [log2_hi', log5_hi]
  have hlogM0 : 0 ≤ Real.log M := Real.log_nonneg hM1
  have hprod : Real.sqrt (M : ℝ) * Real.log M ≤ (((2673 : ℝ) / 2500) * s) * (((199 : ℝ) / 10) + s / 20000) :=
    mul_le_mul hsqM hlogMb hlogM0 (by positivity)
  have hss : 40000 * s ≤ s * s := by nlinarith
  rw [hsN] at hMge hU
  nlinarith

private def primeChain_7 : List ℕ := [37, 41, 43, 47, 53, 59, 67, 73, 83, 89, 101, 113, 127, 139, 157, 179, 199, 227, 257, 293, 331, 373, 421, 479, 547, 619, 701, 797, 907, 1033, 1171, 1327, 1511, 1723, 1951, 2221, 2531, 2887, 3299, 3769, 4297, 4909, 5591, 6389, 7297, 8329, 9511, 10867, 12413, 14177, 16193, 18503, 21143, 24151, 27583, 31517, 36017, 41161, 47041, 53759, 61417, 70183, 80209, 91639, 104729, 119689, 136777, 156307, 178627, 204143, 233297, 266603, 304687, 348209, 397951, 454799, 519769, 593993, 678833, 775807, 886619, 1013267, 1158011, 1323437, 1512493, 1728547, 1975481, 2257691, 2580203, 2948797, 3370051, 3851459, 4401667, 5030471, 5749091, 6570379, 7509001, 8581693, 9807649, 11208733, 12809969, 14639953, 16731371, 19121551, 21853147, 24974993, 28542821, 32620349, 37280381, 42606127, 48692671, 55648759, 63598573, 72684083, 83067521, 94934309, 108496319, 123995771, 141709367, 161953553, 185089757, 211531139, 241749847, 276285539, 315754877, 360862699, 412414511, 471330859, 538663837, 615615811, 703560919, 804069593, 918936673, 1050213331, 1200243787, 1371707137, 1567665287, 1791617449]

set_option maxRecDepth 1000000 in
theorem primeChain_7_prime : ∀ p ∈ primeChain_7, p.Prime := by
  simp only [primeChain_7, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
    implies_true, and_true]
  norm_num

theorem primeChain_7_chain : chainR 8 7 33 primeChain_7 = true := by decide

/-- For every natural number `x ≥ 33` there is a prime `p` with `x < p ≤ 8x/7`. -/
theorem nagura_7 (x : ℕ) (hx : 33 ≤ x) : ∃ p, p.Prime ∧ x < p ∧ 7 * p ≤ 8 * x := by
  rcases lt_or_ge x 1600000000 with h | h
  · exact chainR_cover 8 7 primeChain_7 33 primeChain_7_prime primeChain_7_chain x hx
      ⟨1791617449, by simp [primeChain_7], by omega⟩
  · exact nagura_7_large x h

end Nagura

end NaguraPart


/-! ## Part 3. The tail `i ≥ 2^14` and the assembled theorem. -/


/-!
# Erdős 699 for `j ≤ 2 i` (hence `j ≤ 1.75 i`, `j ≤ 1.6 i`): the tail `i ≥ 2^14` and the assembled theorems

* `big_factor` (extension of the window lemma): a prime `p > j` dividing some `m` with
  `n - i < m ≤ n` divides both `C(n,i)` and `C(n,j)`.
* `gcd_cap`: if no prime `≥ i` divides `g = gcd(C(n,i), C(n,j))`, then
  `g ≤ 4^i · n^{π'(√n+1)}` (primorial bound + Kummer `p^{v_p} ≤ n`, and `v_p ≤ 1` for `p > √n`).
* witeg4's midpoint inequality `C(j,i)(2n+1-i)^i ≤ C(n,i)(2j+1-i)^i` (copied, credit @witeg4).
* Nagura-type `nagura_7` (a prime in `(x, 8x/7]`, `x ≥ 33`; credit TheLittleOne1234, OMA
  proofs/OeisA110835.conjecture.R2.H1.lean) closes `n ≤ 8i`; for `n > 8i` the three bounds above
  are incompatible once `i ≥ 2^14`.
-/

namespace E699Tail
open E699Two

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

/-! ### Elementary exponential-vs-polynomial facts -/

theorem two_pow_ge_sq (k : ℕ) (hk : 14 ≤ k) : 35 * (k + 7) ^ 2 ≤ 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    rw [pow_succ (2:ℕ) k]
    have e : (k + 1 + 7) ^ 2 + (k^2 + 12*k + 34) = 2 * (k + 7) ^ 2 := by ring
    linarith [Nat.zero_le (k^2), Nat.zero_le k]

theorem two_pow_ge_four (k : ℕ) (hk : 14 ≤ k) : (k + 7) ^ 4 ≤ 12 * 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    rw [pow_succ (2:ℕ) k]
    have e : (k + 1 + 7) ^ 4 + (k^4 + 24*k^3 + 204*k^2 + 696*k + 706) = 2 * (k + 7) ^ 4 := by ring
    linarith [Nat.zero_le (k^4), Nat.zero_le (k^3), Nat.zero_le (k^2), Nat.zero_le k]

theorem aux_sqrt362 {s n : ℕ} (h : n < (s+1)*(s+1)) (hn : 131072 ≤ n) : 362 ≤ s := by
  by_contra h'
  have : (s+1)*(s+1) ≤ 362*362 := Nat.mul_le_mul (by omega) (by omega)
  omega

theorem aux_s65 {s n i : ℕ} (hi : 16384 ≤ i) (hss : s*s ≤ n) (hn : n ≤ 64*i) :
    (s+1)*(s+1) ≤ 65*i := by
  have h1 : s ≤ 8000 ∨ 8000 ≤ s := by omega
  rcases h1 with h1 | h1
  · have : (s+1)*(s+1) = s*s + 2*s + 1 := by ring
    omega
  · have h2 : 8000 * s ≤ s * s := Nat.mul_le_mul_right s h1
    have : (s+1)*(s+1) = s*s + 2*s + 1 := by ring
    omega

theorem aux_div3' {a b i : ℕ} (h1 : 3*a ≤ b) (h2 : b < 9*i) : a < 3*i := by omega

theorem two_pow_ge_sq5 (k : ℕ) (hk : 14 ≤ k) : 24 * (k + 5) ^ 2 ≤ 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    rw [pow_succ (2:ℕ) k]
    have e : (k + 1 + 5) ^ 2 + (k^2 + 8*k + 14) = 2 * (k + 5) ^ 2 := by ring
    linarith [Nat.zero_le (k^2), Nat.zero_le k]

theorem pow_61_4_75 (t u : ℕ) : 61 ^ (7 * t + u) * 4 ^ t ≤ 75 ^ (7 * t + u) := by
  rw [pow_add, pow_add, pow_mul, pow_mul]
  have h1 : (61 ^ 7) ^ t * 4 ^ t ≤ (75 ^ 7) ^ t := by
    rw [← mul_pow]; exact Nat.pow_le_pow_left (by norm_num) t
  have h2 : 61 ^ u ≤ 75 ^ u := Nat.pow_le_pow_left (by norm_num) u
  calc (61 ^ 7) ^ t * 61 ^ u * 4 ^ t = ((61 ^ 7) ^ t * 4 ^ t) * 61 ^ u := by ring
    _ ≤ (75 ^ 7) ^ t * 75 ^ u := Nat.mul_le_mul h1 h2

theorem aux_s17 {s n i : ℕ} (hi : 16384 ≤ i) (hss : s*s ≤ n) (hn : n ≤ 16*i) :
    (s+1)*(s+1) ≤ 17*i := by
  have h1 : s ≤ 8000 ∨ 8000 ≤ s := by omega
  rcases h1 with h1 | h1
  · have : (s+1)*(s+1) = s*s + 2*s + 1 := by ring
    omega
  · have h2 : 8000 * s ≤ s * s := Nat.mul_le_mul_right s h1
    have : (s+1)*(s+1) = s*s + 2*s + 1 := by ring
    omega

theorem aux_R1a {x i : ℕ} (hi : 16384 ≤ i) (hx : 24*(x*x) ≤ i*(17*i)) : 7*x + 42 < 6*i := by
  by_contra h
  push Not at h
  have hlt : 7*x < 6*i := by
    by_contra h'
    push Not at h'
    have : (6*i)*(6*i) ≤ (7*x)*(7*x) := Nat.mul_le_mul h' h'
    have hi0 : 0 < i*i := by positivity
    nlinarith
  have h2 : (6*i)*(6*i) ≤ (7*x+42)*(7*x+42) := Nat.mul_le_mul h h
  have h3 : 16384*i ≤ i*i := Nat.mul_le_mul_right i hi
  nlinarith

theorem aux_R1b {x i : ℕ} (hi : 1 ≤ i) (hx : 35*(x*x) ≤ i*(65*i)) : x < 3*i := by
  by_contra h
  push Not at h
  have : (3*i)*(3*i) ≤ x*x := Nat.mul_le_mul h h
  have hi0 : 0 < i*i := by positivity
  nlinarith

theorem aux_div7 {a b i : ℕ} (h1 : 3*a ≤ b) (h2 : 7*b + 42 < 6*i) : a < 2*(i/7) := by omega

theorem aux_div1 {a b i : ℕ} (h1 : 3*a ≤ b) (h2 : b < 3*i) : a < i := by omega

theorem aux_R2' {K S J i : ℕ} (hi : 1 ≤ i) (h1 : K^4 ≤ 12*i) (h2 : S^4 ≤ 16*J)
    (h3 : J ≤ 8*i^3) : K*S < 9*i := by
  by_contra h
  push Not at h
  have a := Nat.pow_le_pow_left h 4
  have b : (K*S)^4 ≤ (12*i)*(16*J) := by rw [mul_pow]; exact Nat.mul_le_mul h1 h2
  have c : (12*i)*(16*J) ≤ (192*i)*(8*i^3) := by
    calc (12*i)*(16*J) = (192*i)*J := by ring
      _ ≤ (192*i)*(8*i^3) := Nat.mul_le_mul_left _ h3
  have d : (9*i)^4 ≤ (192*i)*(8*i^3) := le_trans (le_trans a b) c
  have e1 : (9*i)^4 = 6561 * i^4 := by ring
  have e2 : (192*i)*(8*i^3) = 1536 * i^4 := by ring
  rw [e1, e2] at d
  have : 0 < i^4 := by positivity
  omega

/-! ### The tail -/

set_option maxHeartbeats 4000000 in
/-- The tail: `j ≤ 2i`, `i ≥ 2^14`, all `n`. -/
theorem tail_2 (n i j : ℕ) (hi : 16384 ≤ i) (hij : i < j) (hjn : j ≤ n / 2)
    (hc : j ≤ 2 * i) :
    ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j) := by
  by_contra hcon
  have hcon' : ∀ p : ℕ, p.Prime → i ≤ p → ¬ p ∣ Nat.gcd (n.choose i) (n.choose j) :=
    fun p hp hip hd => hcon ⟨p, hp, hip, hd⟩
  have hjn' : j ≤ n := le_trans hjn (Nat.div_le_self n 2)
  have hn0 : 0 < n := by omega
  obtain ⟨c, -, hcpi, hpow⟩ := counting (by omega) hij hjn hcon'
  have hcube : n ^ 2 ≤ j ^ 3 :=
    cube_bound hn0 (by omega) (le_trans (Nat.mul_le_mul_left 3 hcpi) (prime_bound (by omega))) hpow
  -- Nagura (8/7) closes `n ≤ 8 i`.
  have hbig : 8 * i < n := by
    by_contra hle
    obtain ⟨q, hq, hxq, hq7⟩ := Nagura.nagura_7 (n - i) (by omega)
    obtain ⟨p, hp, hip, hd⟩ := window (by omega) hij hjn hq (by omega) (by omega)
    exact hcon' p hp hip hd
  -- midpoint + gcd cap
  have hB : 0 < j.choose i := Nat.choose_pos hij.le
  have hgpos : 0 < Nat.gcd (n.choose i) (n.choose j) :=
    Nat.gcd_pos_of_pos_left _ (Nat.choose_pos (by omega))
  have hgC : n.choose i ≤ Nat.gcd (n.choose i) (n.choose j) * j.choose i :=
    Nat.le_of_dvd (Nat.mul_pos hgpos hB) (choose_dvd_gcd_mul hij.le)
  have hmid := midpoint_choose (by omega : 0 < i) hij.le hjn'
  have hAB : (2*n+1-i)^i ≤ Nat.gcd (n.choose i) (n.choose j) * (2*j+1-i)^i := by
    have : j.choose i * (2*n+1-i)^i ≤ j.choose i * (Nat.gcd (n.choose i) (n.choose j) * (2*j+1-i)^i) :=
      calc _ ≤ n.choose i * (2*j+1-i)^i := hmid
        _ ≤ (Nat.gcd (n.choose i) (n.choose j) * j.choose i) * (2*j+1-i)^i :=
            Nat.mul_le_mul_right _ hgC
        _ = _ := by ring
    exact Nat.le_of_mul_le_mul_left this hB
  have hcap := gcd_cap hij hjn' hcon'
  set r := (Nat.primesBelow (Nat.sqrt n + 1)).card with hr_def
  set s := Nat.sqrt n with hs_def
  have hss : s * s ≤ n := Nat.sqrt_le n
  have hs1 : n < (s+1)*(s+1) := Nat.lt_succ_sqrt n
  have hs362 : 362 ≤ s := aux_sqrt362 hs1 (by omega)
  have hr : 3 * r ≤ s + 1 := by
    have := prime_bound (i := s + 1) (by omega)
    rwa [← Nat.primesBelow_card_eq_primeCounting'] at this
  clear_value r s
  have hkey : (5*(2*n+1-i))^i ≤ (61*i)^i * n^r := by
    have h20 : 20 * (2*j+1-i) ≤ 61 * i := by omega
    calc (5*(2*n+1-i))^i = 5^i * (2*n+1-i)^i := by rw [mul_pow]
      _ ≤ 5^i * (Nat.gcd (n.choose i) (n.choose j) * (2*j+1-i)^i) := Nat.mul_le_mul_left _ hAB
      _ ≤ 5^i * ((4^i * n^r) * (2*j+1-i)^i) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hcap)
      _ = (20*(2*j+1-i))^i * n^r := by
          rw [show (20:ℕ) = 5*4 by norm_num, mul_pow, mul_pow]; ring
      _ ≤ (61*i)^i * n^r := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h20 i)
  -- binary size of i
  set k := Nat.log 2 i with hk_def
  have hk1 : 2 ^ k ≤ i := Nat.pow_log_le_self 2 (by omega)
  have hk2 : i < 2 ^ (k+1) := Nat.lt_pow_succ_log_self (by norm_num) i
  have hk14 : 14 ≤ k := by
    by_contra h
    have : 2^(k+1) ≤ 2^14 := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  clear_value k
  have hK2 := two_pow_ge_sq k hk14
  have hK25 := two_pow_ge_sq5 k hk14
  have hK4 := two_pow_ge_four k hk14
  have h64 : 64 * i < 2 ^ (k+7) := by
    have : 2 ^ (k+7) = 64 * 2 ^ (k+1) := by rw [show k+7 = (k+1)+6 by omega, pow_add]; ring
    omega
  have h16 : 16 * i < 2 ^ (k+5) := by
    have : 2 ^ (k+5) = 16 * 2 ^ (k+1) := by rw [show k+5 = (k+1)+4 by omega, pow_add]; ring
    omega
  rcases le_or_gt n (16 * i) with hR1a | hR1a'
  · -- `8i < n ≤ 16i`
    have h5 : 75^i ≤ 61^i * n^r := by
      have : i^i * 75^i ≤ i^i * (61^i * n^r) := by
        calc i^i * 75^i = (75*i)^i := by rw [← mul_pow, mul_comm]
          _ ≤ (5*(2*n+1-i))^i := Nat.pow_le_pow_left (by omega) i
          _ ≤ (61*i)^i * n^r := hkey
          _ = i^i * (61^i * n^r) := by rw [mul_pow]; ring
      exact Nat.le_of_mul_le_mul_left this (by positivity)
    have hn2 : n < 2^(k+5) := lt_of_le_of_lt hR1a h16
    have hs17 : (s+1)*(s+1) ≤ 17 * i := aux_s17 hi hss hR1a
    have hKs : 7*((k+5)*(s+1)) + 42 < 6*i := by
      have hx : 24 * (((k+5)*(s+1)) * ((k+5)*(s+1))) ≤ i * (17 * i) := by
        have : 24 * (((k+5)*(s+1)) * ((k+5)*(s+1))) = (24*(k+5)^2) * ((s+1)*(s+1)) := by ring
        rw [this]
        exact Nat.mul_le_mul (le_trans hK25 hk1) hs17
      exact aux_R1a hi hx
    have hexp : (k+5) * r < 2 * (i/7) := by
      have : 3*((k+5)*r) ≤ (k+5)*(s+1) := by
        calc 3*((k+5)*r) = (k+5)*(3*r) := by ring
          _ ≤ (k+5)*(s+1) := Nat.mul_le_mul_left _ hr
      exact aux_div7 this hKs
    have hnr : n^r ≤ 2^((k+5)*r) := by
      rw [pow_mul]; exact Nat.pow_le_pow_left hn2.le r
    have h75 : 61^i * 4^(i/7) ≤ 75^i := by
      have := pow_61_4_75 (i/7) (i%7)
      rwa [Nat.div_add_mod] at this
    have hlt : 61^i * n^r < 75^i := by
      calc 61^i * n^r ≤ 61^i * 2^((k+5)*r) := Nat.mul_le_mul_left _ hnr
        _ < 61^i * 4^(i/7) := by
            apply Nat.mul_lt_mul_of_pos_left _ (by positivity)
            rw [show (4:ℕ) = 2^2 by norm_num, ← pow_mul]
            exact Nat.pow_lt_pow_right (by norm_num) hexp
        _ ≤ 75^i := h75
    exact absurd h5 (not_le.2 hlt)
  rcases le_or_gt n (64 * i) with hR1 | hR2
  · -- `16i < n ≤ 64i`
    have h5 : 155^i ≤ 61^i * n^r := by
      have : i^i * 155^i ≤ i^i * (61^i * n^r) := by
        calc i^i * 155^i = (155*i)^i := by rw [← mul_pow, mul_comm]
          _ ≤ (5*(2*n+1-i))^i := Nat.pow_le_pow_left (by omega) i
          _ ≤ (61*i)^i * n^r := hkey
          _ = i^i * (61^i * n^r) := by rw [mul_pow]; ring
      exact Nat.le_of_mul_le_mul_left this (by positivity)
    have hn2 : n < 2^(k+7) := lt_of_le_of_lt hR1 h64
    have hs65 : (s+1)*(s+1) ≤ 65 * i := aux_s65 hi hss hR1
    have hKs : (k+7)*(s+1) < 3*i := by
      have hx : 35 * (((k+7)*(s+1)) * ((k+7)*(s+1))) ≤ i * (65 * i) := by
        have : 35 * (((k+7)*(s+1)) * ((k+7)*(s+1))) = (35*(k+7)^2) * ((s+1)*(s+1)) := by ring
        rw [this]
        exact Nat.mul_le_mul (le_trans hK2 hk1) hs65
      exact aux_R1b (by omega) hx
    have hexp : (k+7) * r < i := by
      have : 3*((k+7)*r) ≤ (k+7)*(s+1) := by
        calc 3*((k+7)*r) = (k+7)*(3*r) := by ring
          _ ≤ (k+7)*(s+1) := Nat.mul_le_mul_left _ hr
      exact aux_div1 this hKs
    have hnr : n^r ≤ 2^((k+7)*r) := by
      rw [pow_mul]; exact Nat.pow_le_pow_left hn2.le r
    have hlt : 61^i * n^r < 155^i := by
      calc 61^i * n^r ≤ 61^i * 2^((k+7)*r) := Nat.mul_le_mul_left _ hnr
        _ < 61^i * 2^i := by
            apply Nat.mul_lt_mul_of_pos_left _ (by positivity)
            exact Nat.pow_lt_pow_right (by norm_num) hexp
        _ = 122^i := by rw [← mul_pow]; norm_num
        _ ≤ 155^i := Nat.pow_le_pow_left (by norm_num) i
    exact absurd h5 (not_le.2 hlt)
  · -- `n > 64 i`
    have h9 : 9*n ≤ 5*(2*n+1-i) := by omega
    have hni : n^i ≤ (7*i)^i * n^r := by
      have : 9^i * n^i ≤ 9^i * ((7*i)^i * n^r) :=
        calc 9^i * n^i = (9*n)^i := by rw [mul_pow]
          _ ≤ (5*(2*n+1-i))^i := Nat.pow_le_pow_left h9 i
          _ ≤ (61*i)^i * n^r := hkey
          _ ≤ (63*i)^i * n^r := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) i)
          _ = 9^i * ((7*i)^i * n^r) := by rw [show 63*i = 9*(7*i) by ring, mul_pow]; ring
      exact Nat.le_of_mul_le_mul_left this (by positivity)
    have hj3 : j^3 ≤ 8 * i^3 := by
      calc j^3 ≤ (2*i)^3 := Nat.pow_le_pow_left hc 3
        _ = 8 * i^3 := by ring
    have hs4 : (s+1)^4 ≤ 16 * j^3 := by
      have h2s : s + 1 ≤ 2 * s := by omega
      calc (s+1)^4 ≤ (2*s)^4 := Nat.pow_le_pow_left h2s 4
        _ = 16 * (s*s)^2 := by ring
        _ ≤ 16 * n^2 := Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left hss 2)
        _ ≤ 16 * j^3 := Nat.mul_le_mul_left 16 hcube
    have hK12 : (k+7)^4 ≤ 12 * i := le_trans hK4 (Nat.mul_le_mul_left 12 hk1)
    have hKs : (k+7)*(s+1) < 9*i := aux_R2' (by omega) hK12 hs4 hj3
    have hexp : (k+7) * r < 3 * i := by
      have : 3*((k+7)*r) ≤ (k+7)*(s+1) := by
        calc 3*((k+7)*r) = (k+7)*(3*r) := by ring
          _ ≤ (k+7)*(s+1) := Nat.mul_le_mul_left _ hr
      exact aux_div3' this hKs
    have hri : r ≤ i := by
      have h7 : 7 * r ≤ (k+7) * r := Nat.mul_le_mul_right r (by omega)
      have h73 : 7 * r < 3 * i := lt_of_le_of_lt h7 hexp
      omega
    have hsub : n^(i-r) ≤ (7*i)^i := by
      have : n^r * n^(i-r) ≤ n^r * (7*i)^i := by
        rw [← pow_add, Nat.add_sub_cancel' hri]; rw [mul_comm]; exact hni
      exact Nat.le_of_mul_le_mul_left this (by positivity)
    have h64i : (64*i)^i ≤ (64*i)^r * (7*i)^i := by
      calc (64*i)^i = (64*i)^r * (64*i)^(i-r) := by rw [← pow_add, Nat.add_sub_cancel' hri]
        _ ≤ (64*i)^r * n^(i-r) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hR2.le _)
        _ ≤ (64*i)^r * (7*i)^i := Nat.mul_le_mul_left _ hsub
    have h64' : 64^i ≤ (64*i)^r * 7^i := by
      have : i^i * 64^i ≤ i^i * ((64*i)^r * 7^i) := by
        calc i^i * 64^i = (64*i)^i := by rw [← mul_pow, mul_comm]
          _ ≤ (64*i)^r * (7*i)^i := h64i
          _ = i^i * ((64*i)^r * 7^i) := by rw [mul_pow]; ring
      exact Nat.le_of_mul_le_mul_left this (by positivity)
    have hlt : (64*i)^r * 7^i < 64^i := by
      calc (64*i)^r * 7^i ≤ 2^((k+7)*r) * 8^i := by
            apply Nat.mul_le_mul
            · rw [pow_mul]; exact Nat.pow_le_pow_left h64.le r
            · exact Nat.pow_le_pow_left (by norm_num) i
        _ < 2^(3*i) * 8^i := by
            apply Nat.mul_lt_mul_of_pos_right _ (by positivity)
            exact Nat.pow_lt_pow_right (by norm_num) hexp
        _ = 64^i := by rw [pow_mul, ← mul_pow]; norm_num
    exact absurd h64' (not_le.2 hlt)

/-- **Erdős 699 holds whenever `j ≤ 2 i`**, for all `n`. -/
theorem erdos699_of_le_two_mul_all (n i j : ℕ) (hi : 1 ≤ i) (hij : i < j) (hjn : j ≤ n / 2)
    (hc : j ≤ 2 * i) :
    ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j) := by
  by_cases h : 8 * i ^ 3 < 10003223 ^ 2
  · exact E699Two.erdos699_of_le_two_mul n i j hi hij hjn hc h
  · refine tail_2 n i j ?_ hij hjn hc
    by_contra hlt
    push Not at hlt
    apply h
    calc 8 * i ^ 3 ≤ 8 * 16383 ^ 3 := Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left (by omega) 3)
      _ < 10003223 ^ 2 := by norm_num

/-- **Erdős 699 holds whenever `j ≤ 1.75 i`** (precisely `4j ≤ 7i`), for all `n`. -/
theorem erdos699_of_le_7_4_all (n i j : ℕ) (hi : 1 ≤ i) (hij : i < j) (hjn : j ≤ n / 2)
    (hc : 4 * j ≤ 7 * i) :
    ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j) :=
  erdos699_of_le_two_mul_all n i j hi hij hjn (by omega)

/-- **Erdős 699 holds whenever `j ≤ 1.6 i`** (precisely `5j ≤ 8i`), for all `n`. -/
theorem erdos699_of_le_8_5_all (n i j : ℕ) (hi : 1 ≤ i) (hij : i < j) (hjn : j ≤ n / 2)
    (hc : 5 * j ≤ 8 * i) :
    ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j) :=
  erdos699_of_le_7_4_all n i j hi hij hjn (by omega)

/-- The `j ≤ 2 i` result in the exact shape of `Erdos699.erdos_699`, restricted to `j ≤ 2i`. -/
theorem erdos_699_restricted_two_mul :
    ∀ n i j : ℕ, 1 ≤ i → i < j → j ≤ n / 2 → j ≤ 2 * i →
      ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (Nat.choose n i) (Nat.choose n j) :=
  fun n i j hi hij hjn hc => erdos699_of_le_two_mul_all n i j hi hij hjn hc

/-- The `j ≤ 1.75 i` result in the exact shape of `Erdos699.erdos_699`, restricted to `4j ≤ 7i`. -/
theorem erdos_699_restricted_7_4 :
    ∀ n i j : ℕ, 1 ≤ i → i < j → j ≤ n / 2 → 4 * j ≤ 7 * i →
      ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (Nat.choose n i) (Nat.choose n j) :=
  fun n i j hi hij hjn hc => erdos699_of_le_7_4_all n i j hi hij hjn hc

/-- The `j ≤ 1.6 i` result in the exact shape of `Erdos699.erdos_699`, restricted to `5j ≤ 8i`. -/
theorem erdos_699_restricted_8_5 :
    ∀ n i j : ℕ, 1 ≤ i → i < j → j ≤ n / 2 → 5 * j ≤ 8 * i →
      ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (Nat.choose n i) (Nat.choose n j) :=
  fun n i j hi hij hjn hc => erdos699_of_le_8_5_all n i j hi hij hjn hc

end E699Tail

/-! ## Part 4. The reduction. -/

namespace OMA.R_Erdos699_erdos_699_R3

open Erdos699

/-- The middle range `2 i < j ≤ 3 i` (all `n`). -/
def H1 : Prop :=
  ∀ n i j : ℕ, 1 ≤ i → 2 * i < j → j ≤ 3 * i → j ≤ n / 2 →
    ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j)

/-- The far range `j > 3 i` (all `n`). -/
def H2 : Prop :=
  ∀ n i j : ℕ, 1 ≤ i → 3 * i < j → j ≤ n / 2 →
    ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j)

/-- The range `j ≤ 2 i` is proved outright (`E699Tail.erdos_699_restricted_two_mul`); the rest
splits into `H1` and `H2`. -/
theorem main : H1 → H2 → type_of% @Erdos699.erdos_699 := by
  intro h1 h2 n i j hi hij hjn
  by_cases hc : j ≤ 2 * i
  · exact E699Tail.erdos_699_restricted_two_mul n i j hi hij hjn hc
  · by_cases hc3 : j ≤ 3 * i
    · exact h1 n i j hi (by omega) hc3 hjn
    · exact h2 n i j hi (by omega) hjn

end OMA.R_Erdos699_erdos_699_R3
