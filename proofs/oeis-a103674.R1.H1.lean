import OMAReductions.R_oeis_a103674_R1

-- Proof of step oeis-a103674.R1.H1: for 802 < n ≤ 1500 the binary digits of 6! = 720 occur in those of n!.
-- Credit: @goldjoshua81-dev
-- Method: a windowed bit-scan on n! (proved sound against Nat.digits) checked by `decide +kernel` in chunks.

namespace OMA.P_oeis_a103674_R1_H1

/-- `scan p m W k` (with `m = 2 ^ w`): does `p` appear as the low `w` bits of `W >>> i` for some `i < k`. -/
def scan (p m : ℕ) : ℕ → ℕ → Bool
  | _, 0 => false
  | W, k+1 => Nat.beq (Nat.mod W m) p || scan p m (Nat.shiftRight W 1) k

/-- Windowed scan of a big number: test `256` positions at a time on `N % M` (with `M = 2 ^ (w + 256)`),
then drop `256` bits. Keeps every intermediate number small. -/
def scanB (p m M : ℕ) : ℕ → ℕ → Bool
  | _, 0 => false
  | N, k+1 => scan p m (Nat.mod N M) 256 || scanB p m M (Nat.shiftRight N 256) k

theorem prefix_of_mod {p w N : ℕ} (hw : (Nat.digits 2 p).length = w) (h : N % 2 ^ w = p) :
    Nat.digits 2 p <+: Nat.digits 2 N := by
  have hN : N = p + 2 ^ (Nat.digits 2 p).length * (N / 2 ^ w) := by
    rw [hw, ← h]; exact (Nat.mod_add_div N (2 ^ w)).symm
  rw [hN, ← Nat.digits_append_digits (by norm_num)]
  exact List.prefix_append _ _

theorem suffix_half (N : ℕ) : Nat.digits 2 (N / 2) <:+ Nat.digits 2 N := by
  by_cases hN : N = 0
  · subst hN; simp
  · rw [Nat.digits_def' (b := 2) (n := N) (by norm_num) (by omega)]
    exact List.suffix_cons _ _

theorem suffix_shift : ∀ s N, Nat.digits 2 (N >>> s) <:+ Nat.digits 2 N := by
  intro s
  induction s with
  | zero => intro N; simp
  | succ s ih =>
    intro N
    rw [Nat.shiftRight_succ]
    exact (suffix_half _).trans (ih N)

theorem found {p w N : ℕ} (hw : (Nat.digits 2 p).length = w) (i : ℕ) (h : (N >>> i) % 2 ^ w = p) :
    Nat.digits 2 p <:+: Nat.digits 2 N :=
  (prefix_of_mod hw h).isInfix.trans (suffix_shift i N).isInfix

theorem scan_spec {p m : ℕ} : ∀ k W, scan p m W k = true → ∃ i, i < k ∧ (W >>> i) % m = p := by
  intro k
  induction k with
  | zero => intro W h; simp [scan] at h
  | succ k ih =>
    intro W h
    simp only [scan, Bool.or_eq_true, Nat.beq_eq] at h
    rcases h with h | h
    · exact ⟨0, by omega, by simp only [Nat.shiftRight_zero]; exact h⟩
    · obtain ⟨i, hi, h2⟩ := ih _ h
      refine ⟨i + 1, by omega, ?_⟩
      have h3 : Nat.shiftRight W 1 = W >>> 1 := rfl
      rw [h3, ← Nat.shiftRight_add, Nat.add_comm] at h2
      exact h2

theorem window {N w i : ℕ} (hi : i < 256) :
    ((N % 2 ^ (w + 256)) >>> i) % 2 ^ w = (N >>> i) % 2 ^ w := by
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
  have : 2 ^ (w + 256) = 2 ^ i * 2 ^ (w + 256 - i) := by rw [← pow_add]; congr 1; omega
  rw [this, Nat.mod_mul_right_div_self]
  exact Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (by omega))

theorem scanB_spec {p w : ℕ} (hw : (Nat.digits 2 p).length = w) :
    ∀ k N, scanB p (2 ^ w) (2 ^ (w + 256)) N k = true → Nat.digits 2 p <:+: Nat.digits 2 N := by
  intro k
  induction k with
  | zero => intro N h; simp [scanB] at h
  | succ k ih =>
    intro N h
    simp only [scanB, Bool.or_eq_true] at h
    rcases h with h | h
    · obtain ⟨i, hi, h2⟩ := scan_spec _ _ h
      have h3 : Nat.mod N (2 ^ (w + 256)) = N % 2 ^ (w + 256) := rfl
      rw [h3, window hi] at h2
      exact found hw i h2
    · have h2 := ih _ h
      have h3 : Nat.shiftRight N 256 = N >>> 256 := rfl
      rw [h3] at h2
      exact h2.trans (suffix_shift 256 N).isInfix

/-- Check `n, …, n+k-1` with `f = n!` carried along; each scan starts at bit `n - 16`
(any start is sound) and tests `256 * B` positions. -/
def chk (p m M B : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | k+1, n, f => scanB p m M (Nat.shiftRight f (n - 16)) B && chk p m M B k (n+1) (f*(n+1))

theorem chk_spec {p w : ℕ} (hw : (Nat.digits 2 p).length = w) (B : ℕ) : ∀ k n,
    chk p (2 ^ w) (2 ^ (w + 256)) B k n n.factorial = true →
    ∀ m, n ≤ m → m < n + k → Nat.digits 2 p <:+: Nat.digits 2 m.factorial := by
  intro k
  induction k with
  | zero => intro n _ m h1 h2; omega
  | succ k ih =>
    intro n h m h1 h2
    simp only [chk, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
    · have := scanB_spec hw B _ h.1
      have h3 : Nat.shiftRight n.factorial (n - 16) = n.factorial >>> (n - 16) := rfl
      rw [h3] at this
      exact this.trans (suffix_shift _ _).isInfix
    · exact ih (n+1) (by rw [Nat.factorial_succ, mul_comm]; exact h.2) m hlt (by omega)

theorem wlen : (Nat.digits 2 720).length = 10 := by norm_num

theorem c803 : chk 720 (2 ^ 10) (2 ^ (10 + 256)) 64 10 803 (Nat.factorial 803) = true := by decide +kernel
theorem c813 : chk 720 (2 ^ 10) (2 ^ (10 + 256)) 64 10 813 (Nat.factorial 813) = true := by decide +kernel
theorem c823 : chk 720 (2 ^ 10) (2 ^ (10 + 256)) 64 10 823 (Nat.factorial 823) = true := by decide +kernel
theorem c833 : chk 720 (2 ^ 10) (2 ^ (10 + 256)) 64 10 833 (Nat.factorial 833) = true := by decide +kernel
theorem c843 : chk 720 (2 ^ 10) (2 ^ (10 + 256)) 64 10 843 (Nat.factorial 843) = true := by decide +kernel
theorem c853 : chk 720 (2 ^ 10) (2 ^ (10 + 256)) 64 10 853 (Nat.factorial 853) = true := by decide +kernel
theorem c863 : chk 720 (2 ^ 10) (2 ^ (10 + 256)) 64 10 863 (Nat.factorial 863) = true := by decide +kernel
theorem c873 : chk 720 (2 ^ 10) (2 ^ (10 + 256)) 64 10 873 (Nat.factorial 873) = true := by decide +kernel
theorem c883 : chk 720 (2 ^ 10) (2 ^ (10 + 256)) 64 10 883 (Nat.factorial 883) = true := by decide +kernel
theorem c893 : chk 720 (2 ^ 10) (2 ^ (10 + 256)) 64 10 893 (Nat.factorial 893) = true := by decide +kernel
theorem c903 : chk 720 (2 ^ 10) (2 ^ (10 + 256)) 64 10 903 (Nat.factorial 903) = true := by decide +kernel
theorem c913 : chk 720 (2 ^ 10) (2 ^ (10 + 256)) 64 10 913 (Nat.factorial 913) = true := by decide +kernel
theorem c923 : chk 720 (2 ^ 10) (2 ^ (10 + 256)) 64 10 923 (Nat.factorial 923) = true := by decide +kernel
theorem c933 : chk 720 (2 ^ 10) (2 ^ (10 + 256)) 64 10 933 (Nat.factorial 933) = true := by decide +kernel
theorem c943 : chk 720 (2 ^ 10) (2 ^ (10 + 256)) 64 10 943 (Nat.factorial 943) = true := by decide +kernel
theorem c953 : chk 720 (2 ^ 10) (2 ^ (10 + 256)) 64 10 953 (Nat.factorial 953) = true := by decide +kernel
theorem c963 : chk 720 (2 ^ 10) (2 ^ (10 + 256)) 64 10 963 (Nat.factorial 963) = true := by decide +kernel
theorem c973 : chk 720 (2 ^ 10) (2 ^ (10 + 256)) 64 10 973 (Nat.factorial 973) = true := by decide +kernel
theorem c983 : chk 720 (2 ^ 10) (2 ^ (10 + 256)) 64 10 983 (Nat.factorial 983) = true := by decide +kernel
theorem c993 : chk 720 (2 ^ 10) (2 ^ (10 + 256)) 64 10 993 (Nat.factorial 993) = true := by decide +kernel
theorem c1003 : chk 720 (2 ^ 10) (2 ^ (10 + 256)) 64 10 1003 (Nat.factorial 1003) = true := by decide +kernel
theorem c1013 : chk 720 (2 ^ 10) (2 ^ (10 + 256)) 64 10 1013 (Nat.factorial 1013) = true := by decide +kernel
theorem c1023 : chk 720 (2 ^ 10) (2 ^ (10 + 256)) 64 10 1023 (Nat.factorial 1023) = true := by decide +kernel
theorem c1033 : chk 720 (2 ^ 10) (2 ^ (10 + 256)) 64 10 1033 (Nat.factorial 1033) = true := by decide +kernel
theorem c1043 : chk 720 (2 ^ 10) (2 ^ (10 + 256)) 64 10 1043 (Nat.factorial 1043) = true := by decide +kernel
theorem c1053 : chk 720 (2 ^ 10) (2 ^ (10 + 256)) 64 10 1053 (Nat.factorial 1053) = true := by decide +kernel
theorem c1063 : chk 720 (2 ^ 10) (2 ^ (10 + 256)) 64 10 1063 (Nat.factorial 1063) = true := by decide +kernel
theorem c1073 : chk 720 (2 ^ 10) (2 ^ (10 + 256)) 64 10 1073 (Nat.factorial 1073) = true := by decide +kernel
theorem c1083 : chk 720 (2 ^ 10) (2 ^ (10 + 256)) 64 10 1083 (Nat.factorial 1083) = true := by decide +kernel
theorem c1093 : chk 720 (2 ^ 10) (2 ^ (10 + 256)) 64 10 1093 (Nat.factorial 1093) = true := by decide +kernel
theorem c1103 : chk 720 (2 ^ 10) (2 ^ (10 + 256)) 64 10 1103 (Nat.factorial 1103) = true := by decide +kernel
theorem c1113 : chk 720 (2 ^ 10) (2 ^ (10 + 256)) 64 10 1113 (Nat.factorial 1113) = true := by decide +kernel
theorem c1123 : chk 720 (2 ^ 10) (2 ^ (10 + 256)) 64 10 1123 (Nat.factorial 1123) = true := by decide +kernel
theorem c1133 : chk 720 (2 ^ 10) (2 ^ (10 + 256)) 64 10 1133 (Nat.factorial 1133) = true := by decide +kernel
theorem c1143 : chk 720 (2 ^ 10) (2 ^ (10 + 256)) 64 10 1143 (Nat.factorial 1143) = true := by decide +kernel
theorem c1153 : chk 720 (2 ^ 10) (2 ^ (10 + 256)) 64 10 1153 (Nat.factorial 1153) = true := by decide +kernel
theorem c1163 : chk 720 (2 ^ 10) (2 ^ (10 + 256)) 64 10 1163 (Nat.factorial 1163) = true := by decide +kernel
theorem c1173 : chk 720 (2 ^ 10) (2 ^ (10 + 256)) 64 10 1173 (Nat.factorial 1173) = true := by decide +kernel
theorem c1183 : chk 720 (2 ^ 10) (2 ^ (10 + 256)) 64 10 1183 (Nat.factorial 1183) = true := by decide +kernel
theorem c1193 : chk 720 (2 ^ 10) (2 ^ (10 + 256)) 64 10 1193 (Nat.factorial 1193) = true := by decide +kernel
theorem c1203 : chk 720 (2 ^ 10) (2 ^ (10 + 256)) 64 10 1203 (Nat.factorial 1203) = true := by decide +kernel
theorem c1213 : chk 720 (2 ^ 10) (2 ^ (10 + 256)) 64 10 1213 (Nat.factorial 1213) = true := by decide +kernel
theorem c1223 : chk 720 (2 ^ 10) (2 ^ (10 + 256)) 64 10 1223 (Nat.factorial 1223) = true := by decide +kernel
theorem c1233 : chk 720 (2 ^ 10) (2 ^ (10 + 256)) 64 10 1233 (Nat.factorial 1233) = true := by decide +kernel
theorem c1243 : chk 720 (2 ^ 10) (2 ^ (10 + 256)) 64 10 1243 (Nat.factorial 1243) = true := by decide +kernel
theorem c1253 : chk 720 (2 ^ 10) (2 ^ (10 + 256)) 64 10 1253 (Nat.factorial 1253) = true := by decide +kernel
theorem c1263 : chk 720 (2 ^ 10) (2 ^ (10 + 256)) 64 10 1263 (Nat.factorial 1263) = true := by decide +kernel
theorem c1273 : chk 720 (2 ^ 10) (2 ^ (10 + 256)) 64 10 1273 (Nat.factorial 1273) = true := by decide +kernel
theorem c1283 : chk 720 (2 ^ 10) (2 ^ (10 + 256)) 64 10 1283 (Nat.factorial 1283) = true := by decide +kernel
theorem c1293 : chk 720 (2 ^ 10) (2 ^ (10 + 256)) 64 10 1293 (Nat.factorial 1293) = true := by decide +kernel
theorem c1303 : chk 720 (2 ^ 10) (2 ^ (10 + 256)) 64 10 1303 (Nat.factorial 1303) = true := by decide +kernel
theorem c1313 : chk 720 (2 ^ 10) (2 ^ (10 + 256)) 64 10 1313 (Nat.factorial 1313) = true := by decide +kernel
theorem c1323 : chk 720 (2 ^ 10) (2 ^ (10 + 256)) 64 10 1323 (Nat.factorial 1323) = true := by decide +kernel
theorem c1333 : chk 720 (2 ^ 10) (2 ^ (10 + 256)) 64 10 1333 (Nat.factorial 1333) = true := by decide +kernel
theorem c1343 : chk 720 (2 ^ 10) (2 ^ (10 + 256)) 64 10 1343 (Nat.factorial 1343) = true := by decide +kernel
theorem c1353 : chk 720 (2 ^ 10) (2 ^ (10 + 256)) 64 10 1353 (Nat.factorial 1353) = true := by decide +kernel
theorem c1363 : chk 720 (2 ^ 10) (2 ^ (10 + 256)) 64 10 1363 (Nat.factorial 1363) = true := by decide +kernel
theorem c1373 : chk 720 (2 ^ 10) (2 ^ (10 + 256)) 64 10 1373 (Nat.factorial 1373) = true := by decide +kernel
theorem c1383 : chk 720 (2 ^ 10) (2 ^ (10 + 256)) 64 10 1383 (Nat.factorial 1383) = true := by decide +kernel
theorem c1393 : chk 720 (2 ^ 10) (2 ^ (10 + 256)) 64 10 1393 (Nat.factorial 1393) = true := by decide +kernel
theorem c1403 : chk 720 (2 ^ 10) (2 ^ (10 + 256)) 64 10 1403 (Nat.factorial 1403) = true := by decide +kernel
theorem c1413 : chk 720 (2 ^ 10) (2 ^ (10 + 256)) 64 10 1413 (Nat.factorial 1413) = true := by decide +kernel
theorem c1423 : chk 720 (2 ^ 10) (2 ^ (10 + 256)) 64 10 1423 (Nat.factorial 1423) = true := by decide +kernel
theorem c1433 : chk 720 (2 ^ 10) (2 ^ (10 + 256)) 64 10 1433 (Nat.factorial 1433) = true := by decide +kernel
theorem c1443 : chk 720 (2 ^ 10) (2 ^ (10 + 256)) 64 10 1443 (Nat.factorial 1443) = true := by decide +kernel
theorem c1453 : chk 720 (2 ^ 10) (2 ^ (10 + 256)) 64 10 1453 (Nat.factorial 1453) = true := by decide +kernel
theorem c1463 : chk 720 (2 ^ 10) (2 ^ (10 + 256)) 64 10 1463 (Nat.factorial 1463) = true := by decide +kernel
theorem c1473 : chk 720 (2 ^ 10) (2 ^ (10 + 256)) 64 10 1473 (Nat.factorial 1473) = true := by decide +kernel
theorem c1483 : chk 720 (2 ^ 10) (2 ^ (10 + 256)) 64 10 1483 (Nat.factorial 1483) = true := by decide +kernel
theorem c1493 : chk 720 (2 ^ 10) (2 ^ (10 + 256)) 64 8 1493 (Nat.factorial 1493) = true := by decide +kernel

/-- Every `n` with `803 ≤ n ≤ 1500` has the binary digits of `720` inside those of `n!`. -/
theorem range_ok : ∀ n, 803 ≤ n → n ≤ 1500 → Nat.digits 2 720 <:+: Nat.digits 2 n.factorial := by
  intro n h1 h2
  by_cases h803 : n < 813
  · exact chk_spec wlen 64 10 803 c803 n (by omega) (by omega)
  by_cases h813 : n < 823
  · exact chk_spec wlen 64 10 813 c813 n (by omega) (by omega)
  by_cases h823 : n < 833
  · exact chk_spec wlen 64 10 823 c823 n (by omega) (by omega)
  by_cases h833 : n < 843
  · exact chk_spec wlen 64 10 833 c833 n (by omega) (by omega)
  by_cases h843 : n < 853
  · exact chk_spec wlen 64 10 843 c843 n (by omega) (by omega)
  by_cases h853 : n < 863
  · exact chk_spec wlen 64 10 853 c853 n (by omega) (by omega)
  by_cases h863 : n < 873
  · exact chk_spec wlen 64 10 863 c863 n (by omega) (by omega)
  by_cases h873 : n < 883
  · exact chk_spec wlen 64 10 873 c873 n (by omega) (by omega)
  by_cases h883 : n < 893
  · exact chk_spec wlen 64 10 883 c883 n (by omega) (by omega)
  by_cases h893 : n < 903
  · exact chk_spec wlen 64 10 893 c893 n (by omega) (by omega)
  by_cases h903 : n < 913
  · exact chk_spec wlen 64 10 903 c903 n (by omega) (by omega)
  by_cases h913 : n < 923
  · exact chk_spec wlen 64 10 913 c913 n (by omega) (by omega)
  by_cases h923 : n < 933
  · exact chk_spec wlen 64 10 923 c923 n (by omega) (by omega)
  by_cases h933 : n < 943
  · exact chk_spec wlen 64 10 933 c933 n (by omega) (by omega)
  by_cases h943 : n < 953
  · exact chk_spec wlen 64 10 943 c943 n (by omega) (by omega)
  by_cases h953 : n < 963
  · exact chk_spec wlen 64 10 953 c953 n (by omega) (by omega)
  by_cases h963 : n < 973
  · exact chk_spec wlen 64 10 963 c963 n (by omega) (by omega)
  by_cases h973 : n < 983
  · exact chk_spec wlen 64 10 973 c973 n (by omega) (by omega)
  by_cases h983 : n < 993
  · exact chk_spec wlen 64 10 983 c983 n (by omega) (by omega)
  by_cases h993 : n < 1003
  · exact chk_spec wlen 64 10 993 c993 n (by omega) (by omega)
  by_cases h1003 : n < 1013
  · exact chk_spec wlen 64 10 1003 c1003 n (by omega) (by omega)
  by_cases h1013 : n < 1023
  · exact chk_spec wlen 64 10 1013 c1013 n (by omega) (by omega)
  by_cases h1023 : n < 1033
  · exact chk_spec wlen 64 10 1023 c1023 n (by omega) (by omega)
  by_cases h1033 : n < 1043
  · exact chk_spec wlen 64 10 1033 c1033 n (by omega) (by omega)
  by_cases h1043 : n < 1053
  · exact chk_spec wlen 64 10 1043 c1043 n (by omega) (by omega)
  by_cases h1053 : n < 1063
  · exact chk_spec wlen 64 10 1053 c1053 n (by omega) (by omega)
  by_cases h1063 : n < 1073
  · exact chk_spec wlen 64 10 1063 c1063 n (by omega) (by omega)
  by_cases h1073 : n < 1083
  · exact chk_spec wlen 64 10 1073 c1073 n (by omega) (by omega)
  by_cases h1083 : n < 1093
  · exact chk_spec wlen 64 10 1083 c1083 n (by omega) (by omega)
  by_cases h1093 : n < 1103
  · exact chk_spec wlen 64 10 1093 c1093 n (by omega) (by omega)
  by_cases h1103 : n < 1113
  · exact chk_spec wlen 64 10 1103 c1103 n (by omega) (by omega)
  by_cases h1113 : n < 1123
  · exact chk_spec wlen 64 10 1113 c1113 n (by omega) (by omega)
  by_cases h1123 : n < 1133
  · exact chk_spec wlen 64 10 1123 c1123 n (by omega) (by omega)
  by_cases h1133 : n < 1143
  · exact chk_spec wlen 64 10 1133 c1133 n (by omega) (by omega)
  by_cases h1143 : n < 1153
  · exact chk_spec wlen 64 10 1143 c1143 n (by omega) (by omega)
  by_cases h1153 : n < 1163
  · exact chk_spec wlen 64 10 1153 c1153 n (by omega) (by omega)
  by_cases h1163 : n < 1173
  · exact chk_spec wlen 64 10 1163 c1163 n (by omega) (by omega)
  by_cases h1173 : n < 1183
  · exact chk_spec wlen 64 10 1173 c1173 n (by omega) (by omega)
  by_cases h1183 : n < 1193
  · exact chk_spec wlen 64 10 1183 c1183 n (by omega) (by omega)
  by_cases h1193 : n < 1203
  · exact chk_spec wlen 64 10 1193 c1193 n (by omega) (by omega)
  by_cases h1203 : n < 1213
  · exact chk_spec wlen 64 10 1203 c1203 n (by omega) (by omega)
  by_cases h1213 : n < 1223
  · exact chk_spec wlen 64 10 1213 c1213 n (by omega) (by omega)
  by_cases h1223 : n < 1233
  · exact chk_spec wlen 64 10 1223 c1223 n (by omega) (by omega)
  by_cases h1233 : n < 1243
  · exact chk_spec wlen 64 10 1233 c1233 n (by omega) (by omega)
  by_cases h1243 : n < 1253
  · exact chk_spec wlen 64 10 1243 c1243 n (by omega) (by omega)
  by_cases h1253 : n < 1263
  · exact chk_spec wlen 64 10 1253 c1253 n (by omega) (by omega)
  by_cases h1263 : n < 1273
  · exact chk_spec wlen 64 10 1263 c1263 n (by omega) (by omega)
  by_cases h1273 : n < 1283
  · exact chk_spec wlen 64 10 1273 c1273 n (by omega) (by omega)
  by_cases h1283 : n < 1293
  · exact chk_spec wlen 64 10 1283 c1283 n (by omega) (by omega)
  by_cases h1293 : n < 1303
  · exact chk_spec wlen 64 10 1293 c1293 n (by omega) (by omega)
  by_cases h1303 : n < 1313
  · exact chk_spec wlen 64 10 1303 c1303 n (by omega) (by omega)
  by_cases h1313 : n < 1323
  · exact chk_spec wlen 64 10 1313 c1313 n (by omega) (by omega)
  by_cases h1323 : n < 1333
  · exact chk_spec wlen 64 10 1323 c1323 n (by omega) (by omega)
  by_cases h1333 : n < 1343
  · exact chk_spec wlen 64 10 1333 c1333 n (by omega) (by omega)
  by_cases h1343 : n < 1353
  · exact chk_spec wlen 64 10 1343 c1343 n (by omega) (by omega)
  by_cases h1353 : n < 1363
  · exact chk_spec wlen 64 10 1353 c1353 n (by omega) (by omega)
  by_cases h1363 : n < 1373
  · exact chk_spec wlen 64 10 1363 c1363 n (by omega) (by omega)
  by_cases h1373 : n < 1383
  · exact chk_spec wlen 64 10 1373 c1373 n (by omega) (by omega)
  by_cases h1383 : n < 1393
  · exact chk_spec wlen 64 10 1383 c1383 n (by omega) (by omega)
  by_cases h1393 : n < 1403
  · exact chk_spec wlen 64 10 1393 c1393 n (by omega) (by omega)
  by_cases h1403 : n < 1413
  · exact chk_spec wlen 64 10 1403 c1403 n (by omega) (by omega)
  by_cases h1413 : n < 1423
  · exact chk_spec wlen 64 10 1413 c1413 n (by omega) (by omega)
  by_cases h1423 : n < 1433
  · exact chk_spec wlen 64 10 1423 c1423 n (by omega) (by omega)
  by_cases h1433 : n < 1443
  · exact chk_spec wlen 64 10 1433 c1433 n (by omega) (by omega)
  by_cases h1443 : n < 1453
  · exact chk_spec wlen 64 10 1443 c1443 n (by omega) (by omega)
  by_cases h1453 : n < 1463
  · exact chk_spec wlen 64 10 1453 c1453 n (by omega) (by omega)
  by_cases h1463 : n < 1473
  · exact chk_spec wlen 64 10 1463 c1463 n (by omega) (by omega)
  by_cases h1473 : n < 1483
  · exact chk_spec wlen 64 10 1473 c1473 n (by omega) (by omega)
  by_cases h1483 : n < 1493
  · exact chk_spec wlen 64 10 1483 c1483 n (by omega) (by omega)
  exact chk_spec wlen 64 8 1493 c1493 n (by omega) (by omega)

end OMA.P_oeis_a103674_R1_H1
theorem OMA.solution : OMA.R_oeis_a103674_R1.H1 := by
  intro n h1 h2
  exact List.reverse_infix.mpr (OMA.P_oeis_a103674_R1_H1.range_ok n (by omega) h2)
