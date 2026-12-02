import OMAReductions.R_oeis_a279142_R1
open OMA.S_oeis_a279142 PowerSeries
namespace OMA.R_oeis_a279142_R1

def initialValue (n : ℕ) : ℚ :=
  if n = 0 then 1 else
  if n = 1 then 0 else
  if n = 2 then 101 else
  if n = 3 then 0 else
  if n = 4 then 10101 else
  if n = 5 then 0 else
  if n = 6 then 1010101 else
  if n = 7 then 0 else
  if n = 8 then 101110101 else
  if n = 9 then 10100000 else
  if n = 10 then 10000010101 else
  if n = 11 then 1110000000 else
  if n = 12 then 1010101110101 else
  if n = 13 then 10100000 else
  if n = 14 then 101010000010101 else
  if n = 15 then 1110000000 else
  0

def correction (n : ℕ) : ℚ :=
  if n % 6 = 0 then 1010101100000 else
  if n % 6 = 1 then 1010000 else
  if n % 6 = 2 then 1010099990000 else
  if n % 6 = 3 then 1110000 else
  if n % 6 = 4 then 1010101000000 else
  0

lemma correction_rec (n : ℕ) : correction (n+4) + correction (n+3) - correction (n+1) - correction n = 0 := by
  have hn : n % 6 < 6 := Nat.mod_lt n (by decide)
  have cases : n%6=0 ∨ n%6=1 ∨ n%6=2 ∨ n%6=3 ∨ n%6=4 ∨ n%6=5 := by omega
  rcases cases with h | h | h | h | h | h <;> norm_num [correction, Nat.add_mod, h]
lemma recurrence (f : ℕ → ℚ) (h : ∀ n : ℕ, f (n+12) = f (n+4) + 10^n * correction n) : (∀ n : ℕ, 16 ≤ n → f n = -10 * f (n - 1) + 1000 * f (n - 3) + 10000 * f (n - 4) + f (n - 8) + 10 * f (n - 9) - 1000 * f (n - 11) - 10000 * f (n - 12)) := by
  intro n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  have h0 := h k
  have h1 := h (k+1)
  have h3 := h (k+3)
  have h4 := h (k+4)
  have hc := correction_rec k
  norm_num [Nat.add_assoc, Nat.add_comm 16 k, Nat.add_sub_assoc] at h0 h1 h3 h4 ⊢
  simp only [pow_add] at h1 h3 h4
  norm_num at h1 h3 h4
  linear_combination h4 + 10*h3 - 1000*h1 - 10000*h0 + (10000*(10^k:ℚ))*hc
set_option maxHeartbeats 2000000 in
lemma gf_proof (f : ℕ → ℚ) (hf : ∀ n : ℕ, n < 16 → f n = initialValue n) (hr : (∀ n : ℕ, 16 ≤ n → f n = -10 * f (n - 1) + 1000 * f (n - 3) + 10000 * f (n - 4) + f (n - 8) + 10 * f (n - 9) - 1000 * f (n - 11) - 10000 * f (n - 12))) : (PowerSeries.mk f * (10000 * X ^ 12 + 1000 * X ^ 11 - 10 * X ^ 9 - X ^ 8 - 10000 * X ^ 4 - 1000 * X ^ 3 + 10 * X + 1 : PowerSeries ℚ) = -11100000000000 * X ^ 15 - 100000000000 * X ^ 14 + 11100000 * X ^ 13 + 100000 * X ^ 12 + 11100000 * X ^ 9 + 100100 * X ^ 8 + 10 * X ^ 7 + 101 * X ^ 6 + 10 * X ^ 5 + 101 * X ^ 4 + 10 * X ^ 3 + 101 * X ^ 2 + 10 * X + 1) := by
  let p := PowerSeries.mk f
  change p * _ = _
  have c1 : (C (1:ℚ) : PowerSeries ℚ) = 1 := map_natCast C 1
  have c10 : (C (10:ℚ) : PowerSeries ℚ) = 10 := map_natCast C 10
  have c101 : (C (101:ℚ) : PowerSeries ℚ) = 101 := map_natCast C 101
  have c1000 : (C (1000:ℚ) : PowerSeries ℚ) = 1000 := map_natCast C 1000
  have c10000 : (C (10000:ℚ) : PowerSeries ℚ) = 10000 := map_natCast C 10000
  have c100000 : (C (100000:ℚ) : PowerSeries ℚ) = 100000 := map_natCast C 100000
  have c100100 : (C (100100:ℚ) : PowerSeries ℚ) = 100100 := map_natCast C 100100
  have c11100000 : (C (11100000:ℚ) : PowerSeries ℚ) = 11100000 := map_natCast C 11100000
  have c100000000000 : (C (100000000000:ℚ) : PowerSeries ℚ) = 100000000000 := map_natCast C 100000000000
  have c11100000000000 : (C (11100000000000:ℚ) : PowerSeries ℚ) = 11100000000000 := map_natCast C 11100000000000
  rw [show p * _ = (10000 : ℚ) • (p * X ^ 12) + (1000 : ℚ) • (p * X ^ 11) - (10 : ℚ) • (p * X ^ 9) - (1 : ℚ) • (p * X ^ 8) - (10000 : ℚ) • (p * X ^ 4) - (1000 : ℚ) • (p * X ^ 3) + (10 : ℚ) • (p * X ^ 1) + (1 : ℚ) • (p * X ^ 0) by
    simp only [PowerSeries.smul_eq_C_mul, c1, c10, c1000, c10000]
    ring, show (-11100000000000 * X ^ 15 - 100000000000 * X ^ 14 + 11100000 * X ^ 13 + 100000 * X ^ 12 + 11100000 * X ^ 9 + 100100 * X ^ 8 + 10 * X ^ 7 + 101 * X ^ 6 + 10 * X ^ 5 + 101 * X ^ 4 + 10 * X ^ 3 + 101 * X ^ 2 + 10 * X + 1 : PowerSeries ℚ) = -(11100000000000 : ℚ) • (X ^ 15 : PowerSeries ℚ) - (100000000000 : ℚ) • (X ^ 14 : PowerSeries ℚ) + (11100000 : ℚ) • (X ^ 13 : PowerSeries ℚ) + (100000 : ℚ) • (X ^ 12 : PowerSeries ℚ) + (11100000 : ℚ) • (X ^ 9 : PowerSeries ℚ) + (100100 : ℚ) • (X ^ 8 : PowerSeries ℚ) + (10 : ℚ) • (X ^ 7 : PowerSeries ℚ) + (101 : ℚ) • (X ^ 6 : PowerSeries ℚ) + (10 : ℚ) • (X ^ 5 : PowerSeries ℚ) + (101 : ℚ) • (X ^ 4 : PowerSeries ℚ) + (10 : ℚ) • (X ^ 3 : PowerSeries ℚ) + (101 : ℚ) • (X ^ 2 : PowerSeries ℚ) + (10 : ℚ) • (X ^ 1 : PowerSeries ℚ) + (1 : ℚ) • (X ^ 0 : PowerSeries ℚ) by
    simp only [PowerSeries.smul_eq_C_mul, map_neg, c1, c10, c101, c100000, c100100, c11100000, c100000000000, c11100000000000]
    ring]
  ext n
  simp only [map_add, map_sub, map_smul, coeff_mul_X_pow', coeff_X_pow, p, coeff_mk]
  have h0 : f 0 = 1 := by simpa [initialValue] using hf 0 (by decide)
  have h1 : f 1 = 0 := by simpa [initialValue] using hf 1 (by decide)
  have h2 : f 2 = 101 := by simpa [initialValue] using hf 2 (by decide)
  have h3 : f 3 = 0 := by simpa [initialValue] using hf 3 (by decide)
  have h4 : f 4 = 10101 := by simpa [initialValue] using hf 4 (by decide)
  have h5 : f 5 = 0 := by simpa [initialValue] using hf 5 (by decide)
  have h6 : f 6 = 1010101 := by simpa [initialValue] using hf 6 (by decide)
  have h7 : f 7 = 0 := by simpa [initialValue] using hf 7 (by decide)
  have h8 : f 8 = 101110101 := by simpa [initialValue] using hf 8 (by decide)
  have h9 : f 9 = 10100000 := by simpa [initialValue] using hf 9 (by decide)
  have h10 : f 10 = 10000010101 := by simpa [initialValue] using hf 10 (by decide)
  have h11 : f 11 = 1110000000 := by simpa [initialValue] using hf 11 (by decide)
  have h12 : f 12 = 1010101110101 := by simpa [initialValue] using hf 12 (by decide)
  have h13 : f 13 = 10100000 := by simpa [initialValue] using hf 13 (by decide)
  have h14 : f 14 = 101010000010101 := by simpa [initialValue] using hf 14 (by decide)
  have h15 : f 15 = 1110000000 := by simpa [initialValue] using hf 15 (by decide)
  by_cases hn : n < 16
  · interval_cases n <;> norm_num [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]
  · have hn' : 16 ≤ n := by omega
    have hh := hr n hn'
    have b1 : 1 ≤ n := by omega
    have b3 : 3 ≤ n := by omega
    have b4 : 4 ≤ n := by omega
    have b8 : 8 ≤ n := by omega
    have b9 : 9 ≤ n := by omega
    have b11 : 11 ≤ n := by omega
    have b12 : 12 ≤ n := by omega
    have e0 : n ≠ 0 := by omega
    have e15 : n ≠ 15 := by omega
    have e14 : n ≠ 14 := by omega
    have e13 : n ≠ 13 := by omega
    have e12 : n ≠ 12 := by omega
    have e9 : n ≠ 9 := by omega
    have e8 : n ≠ 8 := by omega
    have e7 : n ≠ 7 := by omega
    have e6 : n ≠ 6 := by omega
    have e5 : n ≠ 5 := by omega
    have e4 : n ≠ 4 := by omega
    have e3 : n ≠ 3 := by omega
    have e2 : n ≠ 2 := by omega
    have e1 : n ≠ 1 := by omega
    simp [b1, b3, b4, b8, b9, b11, b12, e0, e15, e14, e13, e12, e9, e8, e7, e6, e5, e4, e3, e2, e1]
    linarith
end OMA.R_oeis_a279142_R1

theorem OMA.solution : OMA.R_oeis_a279142_R1.H2 := by
  change ∀ f : ℕ → ℚ, (∀ n : ℕ, n < 16 → f n = OMA.R_oeis_a279142_R1.initialValue n) → _
  intro f hf h
  have hr := OMA.R_oeis_a279142_R1.recurrence f h
  exact ⟨hr, OMA.R_oeis_a279142_R1.gf_proof f hf hr⟩
