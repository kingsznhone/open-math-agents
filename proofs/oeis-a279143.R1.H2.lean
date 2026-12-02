import OMAReductions.R_oeis_a279143_R1
open OMA.S_oeis_a279143 PowerSeries
namespace OMA.R_oeis_a279143_R1

def initialValue (n : ℕ) : ℚ :=
  if n = 0 then 1 else
  if n = 1 then 0 else
  if n = 2 then 5 else
  if n = 3 then 0 else
  if n = 4 then 21 else
  if n = 5 then 0 else
  if n = 6 then 85 else
  if n = 7 then 0 else
  if n = 8 then 349 else
  if n = 9 then 20 else
  if n = 10 then 1345 else
  if n = 11 then 28 else
  if n = 12 then 5589 else
  if n = 13 then 320 else
  if n = 14 then 21525 else
  if n = 15 then 448 else
  0

def correction (n : ℕ) : ℚ :=
  if n % 6 = 0 then 213 else
  if n % 6 = 1 then 320 else
  if n % 6 = 2 then -235 else
  if n % 6 = 3 then 448 else
  if n % 6 = 4 then 85 else
  0

lemma correction_rec (n : ℕ) : correction (n+4) + correction (n+3) - correction (n+1) - correction n = 0 := by
  have hn : n % 6 < 6 := Nat.mod_lt n (by decide)
  have cases : n%6=0 ∨ n%6=1 ∨ n%6=2 ∨ n%6=3 ∨ n%6=4 ∨ n%6=5 := by omega
  rcases cases with h | h | h | h | h | h <;> norm_num [correction, Nat.add_mod, h]
lemma recurrence (f : ℕ → ℚ) (h : ∀ n : ℕ, f (n+12) = 256*f (n+4) + correction n) : (∀ n : ℕ, 16 ≤ n → f n = -f (n - 1) + f (n - 3) + f (n - 4) + 256 * f (n - 8) + 256 * f (n - 9) - 256 * f (n - 11) - 256 * f (n - 12)) := by
  intro n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  have h0 := h k
  have h1 := h (k+1)
  have h3 := h (k+3)
  have h4 := h (k+4)
  have hc := correction_rec k
  norm_num [Nat.add_assoc, Nat.add_comm 16 k, Nat.add_sub_assoc] at h0 h1 h3 h4 ⊢
  linear_combination h4 + h3 - h1 - h0 + hc
set_option maxHeartbeats 2000000 in
lemma gf_proof (f : ℕ → ℚ) (hf : ∀ n : ℕ, n < 16 → f n = initialValue n) (hr : (∀ n : ℕ, 16 ≤ n → f n = -f (n - 1) + f (n - 3) + f (n - 4) + 256 * f (n - 8) + 256 * f (n - 9) - 256 * f (n - 11) - 256 * f (n - 12))) : (PowerSeries.mk f * (256 * X ^ 12 + 256 * X ^ 11 - 256 * X ^ 9 - 256 * X ^ 8 - X ^ 4 - X ^ 3 + X + 1 : PowerSeries ℚ) = -28 * X ^ 15 - 8 * X ^ 14 + 448 * X ^ 13 + 128 * X ^ 12 + 28 * X ^ 9 + 72 * X ^ 8 + 64 * X ^ 7 + 80 * X ^ 6 + 16 * X ^ 5 + 20 * X ^ 4 + 4 * X ^ 3 + 5 * X ^ 2 + X + 1) := by
  let p := PowerSeries.mk f
  change p * _ = _
  have c1 : (C (1:ℚ) : PowerSeries ℚ) = 1 := map_natCast C 1
  have c4 : (C (4:ℚ) : PowerSeries ℚ) = 4 := map_natCast C 4
  have c5 : (C (5:ℚ) : PowerSeries ℚ) = 5 := map_natCast C 5
  have c8 : (C (8:ℚ) : PowerSeries ℚ) = 8 := map_natCast C 8
  have c16 : (C (16:ℚ) : PowerSeries ℚ) = 16 := map_natCast C 16
  have c20 : (C (20:ℚ) : PowerSeries ℚ) = 20 := map_natCast C 20
  have c28 : (C (28:ℚ) : PowerSeries ℚ) = 28 := map_natCast C 28
  have c64 : (C (64:ℚ) : PowerSeries ℚ) = 64 := map_natCast C 64
  have c72 : (C (72:ℚ) : PowerSeries ℚ) = 72 := map_natCast C 72
  have c80 : (C (80:ℚ) : PowerSeries ℚ) = 80 := map_natCast C 80
  have c128 : (C (128:ℚ) : PowerSeries ℚ) = 128 := map_natCast C 128
  have c256 : (C (256:ℚ) : PowerSeries ℚ) = 256 := map_natCast C 256
  have c448 : (C (448:ℚ) : PowerSeries ℚ) = 448 := map_natCast C 448
  rw [show p * _ = (256 : ℚ) • (p * X ^ 12) + (256 : ℚ) • (p * X ^ 11) - (256 : ℚ) • (p * X ^ 9) - (256 : ℚ) • (p * X ^ 8) - (1 : ℚ) • (p * X ^ 4) - (1 : ℚ) • (p * X ^ 3) + (1 : ℚ) • (p * X ^ 1) + (1 : ℚ) • (p * X ^ 0) by
    simp only [PowerSeries.smul_eq_C_mul, c1, c256]
    ring, show (-28 * X ^ 15 - 8 * X ^ 14 + 448 * X ^ 13 + 128 * X ^ 12 + 28 * X ^ 9 + 72 * X ^ 8 + 64 * X ^ 7 + 80 * X ^ 6 + 16 * X ^ 5 + 20 * X ^ 4 + 4 * X ^ 3 + 5 * X ^ 2 + X + 1 : PowerSeries ℚ) = -(28 : ℚ) • (X ^ 15 : PowerSeries ℚ) - (8 : ℚ) • (X ^ 14 : PowerSeries ℚ) + (448 : ℚ) • (X ^ 13 : PowerSeries ℚ) + (128 : ℚ) • (X ^ 12 : PowerSeries ℚ) + (28 : ℚ) • (X ^ 9 : PowerSeries ℚ) + (72 : ℚ) • (X ^ 8 : PowerSeries ℚ) + (64 : ℚ) • (X ^ 7 : PowerSeries ℚ) + (80 : ℚ) • (X ^ 6 : PowerSeries ℚ) + (16 : ℚ) • (X ^ 5 : PowerSeries ℚ) + (20 : ℚ) • (X ^ 4 : PowerSeries ℚ) + (4 : ℚ) • (X ^ 3 : PowerSeries ℚ) + (5 : ℚ) • (X ^ 2 : PowerSeries ℚ) + (1 : ℚ) • (X ^ 1 : PowerSeries ℚ) + (1 : ℚ) • (X ^ 0 : PowerSeries ℚ) by
    simp only [PowerSeries.smul_eq_C_mul, map_neg, c1, c4, c5, c8, c16, c20, c28, c64, c72, c80, c128, c448]
    ring]
  ext n
  simp only [map_add, map_sub, map_smul, coeff_mul_X_pow', coeff_X_pow, p, coeff_mk]
  have h0 : f 0 = 1 := by simpa [initialValue] using hf 0 (by decide)
  have h1 : f 1 = 0 := by simpa [initialValue] using hf 1 (by decide)
  have h2 : f 2 = 5 := by simpa [initialValue] using hf 2 (by decide)
  have h3 : f 3 = 0 := by simpa [initialValue] using hf 3 (by decide)
  have h4 : f 4 = 21 := by simpa [initialValue] using hf 4 (by decide)
  have h5 : f 5 = 0 := by simpa [initialValue] using hf 5 (by decide)
  have h6 : f 6 = 85 := by simpa [initialValue] using hf 6 (by decide)
  have h7 : f 7 = 0 := by simpa [initialValue] using hf 7 (by decide)
  have h8 : f 8 = 349 := by simpa [initialValue] using hf 8 (by decide)
  have h9 : f 9 = 20 := by simpa [initialValue] using hf 9 (by decide)
  have h10 : f 10 = 1345 := by simpa [initialValue] using hf 10 (by decide)
  have h11 : f 11 = 28 := by simpa [initialValue] using hf 11 (by decide)
  have h12 : f 12 = 5589 := by simpa [initialValue] using hf 12 (by decide)
  have h13 : f 13 = 320 := by simpa [initialValue] using hf 13 (by decide)
  have h14 : f 14 = 21525 := by simpa [initialValue] using hf 14 (by decide)
  have h15 : f 15 = 448 := by simpa [initialValue] using hf 15 (by decide)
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
    have e1 : n ≠ 1 := by omega
    have e2 : n ≠ 2 := by omega
    have e3 : n ≠ 3 := by omega
    have e4 : n ≠ 4 := by omega
    have e5 : n ≠ 5 := by omega
    have e6 : n ≠ 6 := by omega
    have e7 : n ≠ 7 := by omega
    have e8 : n ≠ 8 := by omega
    have e9 : n ≠ 9 := by omega
    have e12 : n ≠ 12 := by omega
    have e13 : n ≠ 13 := by omega
    have e14 : n ≠ 14 := by omega
    have e15 : n ≠ 15 := by omega
    simp [b1, b3, b4, b8, b9, b11, b12, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e12, e13, e14, e15]
    linarith
end OMA.R_oeis_a279143_R1

theorem OMA.solution : OMA.R_oeis_a279143_R1.H2 := by
  change ∀ f : ℕ → ℚ, (∀ n : ℕ, n < 16 → f n = OMA.R_oeis_a279143_R1.initialValue n) → _
  intro f hf h
  have hr := OMA.R_oeis_a279143_R1.recurrence f h
  exact ⟨hr, OMA.R_oeis_a279143_R1.gf_proof f hf hr⟩
