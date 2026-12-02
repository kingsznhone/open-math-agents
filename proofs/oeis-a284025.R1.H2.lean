import OMAReductions.R_oeis_a284025_R1

open PowerSeries

set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_oeis_a284025_R1.H2 := by
  intro f p hrec hlo hhi
  let s := PowerSeries.mk f
  have hexpand : s * ((X - 1) * (X + 1) * (10 * X - 1) * (X ^ 2 + 1) * (100 * X ^ 2 + 1) * (X ^ 4 + 1) : PowerSeries ℚ) =
      s - (10 : ℕ) • (s * X ^ 1) + (100 : ℕ) • (s * X ^ 2) - (1000 : ℕ) • (s * X ^ 3) -
        s * X ^ 8 + (10 : ℕ) • (s * X ^ 9) - (100 : ℕ) • (s * X ^ 10) + (1000 : ℕ) • (s * X ^ 11) := by
    simp only [nsmul_eq_mul]
    ring
  ext n
  by_cases hn : n < 33
  · exact hlo n hn
  · have hn' : 33 ≤ n := by omega
    rw [hhi n hn', hexpand]
    simp only [map_add, map_sub, map_nsmul, coeff_mul_X_pow', s, coeff_mk]
    simp only [nsmul_eq_mul]
    simp only [show 1 ≤ n by omega, show 2 ≤ n by omega, show 3 ≤ n by omega,
      show 8 ≤ n by omega, show 9 ≤ n by omega, show 10 ≤ n by omega,
      show 11 ≤ n by omega, ite_true]
    norm_num only [Nat.cast_ofNat]
    linarith [hrec n hn']
