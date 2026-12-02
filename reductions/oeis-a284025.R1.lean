import OMAStatements.S_oeis_a284025

namespace OMA.R_oeis_a284025_R1

open OMA.S_oeis_a284025 PowerSeries

def H1 : Prop :=
  ∀ n : ℕ, a n =
    if n < 22 then
      ([1, 11, 111, 1011, 10011, 110111, 1111111, 11101011, 111010011, 1011110111, 10110111111, 101001101011, 1010010010011, 10110001110111, 100110011111111, 1101100011101011, 11111000011010011, 111010000111110111, 1110100011010111111, 10101000100001101011, 100010001000010010011, 1100100010000001110111] : List ℤ).getD n 0
    else
      (10 : ℤ) ^ n +
        (if n % 4 = 1 ∨ n % 4 = 2 then (10 : ℤ) ^ (n - 1) else 0) +
        ([11010011, 111110111, 11010111111, 100001101011,
          1000010010011, 10000001110111, 11111111, 11101011] : List ℤ).getD (n % 8) 0

def H2 : Prop :=
  ∀ f : ℕ → ℚ, ∀ p : PowerSeries ℚ,
    (∀ n : ℕ, 33 ≤ n → f n = 10 * f (n - 1) - 100 * f (n - 2) + 1000 * f (n - 3) + f (n - 8) - 10 * f (n - 9) + 100 * f (n - 10) - 1000 * f (n - 11)) →
    (∀ n : ℕ, n < 33 → coeff n (PowerSeries.mk f * ((X - 1) * (X + 1) * (10 * X - 1) * (X ^ 2 + 1) * (100 * X ^ 2 + 1) * (X ^ 4 + 1) : PowerSeries ℚ)) = coeff n p) →
    (∀ n : ℕ, 33 ≤ n → coeff n p = 0) →
    PowerSeries.mk f * ((X - 1) * (X + 1) * (10 * X - 1) * (X ^ 2 + 1) * (100 * X ^ 2 + 1) * (X ^ 4 + 1) : PowerSeries ℚ) = p

set_option maxHeartbeats 2000000 in
lemma axis_recurrence (h : H1) :
    ∀ n : ℕ, 33 ≤ n → (a n : ℚ) = 10 * (a (n - 1) : ℚ) - 100 * (a (n - 2) : ℚ) + 1000 * (a (n - 3) : ℚ) + (a (n - 8) : ℚ) - 10 * (a (n - 9) : ℚ) + 100 * (a (n - 10) : ℚ) - 1000 * (a (n - 11) : ℚ) := by
  intro n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  simp only [Nat.add_comm 33 k]
  have hform (j : ℕ) (hj : 22 ≤ j) :
      a j = (10 : ℤ) ^ j +
        (if j % 4 = 1 ∨ j % 4 = 2 then (10 : ℤ) ^ (j - 1) else 0) +
        ([11010011, 111110111, 11010111111, 100001101011,
          1000010010011, 10000001110111, 11111111, 11101011] : List ℤ).getD (j % 8) 0 := by
    simpa only [show ¬j < 22 by omega, ite_false] using h j
  have hsub (j : ℕ) (hj : j ≤ 11) : k + 33 - j = k + (33 - j) := by omega
  simp only [hsub 1 (by decide), hsub 2 (by decide), hsub 3 (by decide),
    hsub 8 (by decide), hsub 9 (by decide), hsub 10 (by decide), hsub 11 (by decide)]
  rw [hform _ (by omega), hform _ (by omega), hform _ (by omega),
    hform _ (by omega), hform _ (by omega), hform _ (by omega),
    hform _ (by omega), hform _ (by omega)]
  have h8 : k % 8 < 8 := Nat.mod_lt _ (by decide)
  interval_cases hk : k % 8 <;>
    have hk4 : k % 4 = (k % 8) % 4 := by omega
  all_goals
    norm_num [Nat.add_mod, hk, hk4, pow_add, show k + 33 - 1 = k + 32 by omega]
    <;> ring


set_option maxHeartbeats 4000000 in
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a284025.main := by
  intro h1 h2
  have hr := axis_recurrence h1
  unfold H1 at h1
  refine ⟨hr, ?_⟩
  let f : ℕ → ℚ := fun n => (a n : ℚ)
  let s := PowerSeries.mk f
  let p : PowerSeries ℚ := 100000000000000000000 * X ^ 32 + 101000000000000000000 * X ^ 30 + 1000000000000000000 * X ^ 28 + 1010000000000000000 * X ^ 27 - 10000000000000000 * X ^ 26 - 9900000000000000 * X ^ 25 - 100010001000000000000 * X ^ 24 - 101000000000000 * X ^ 23 - 101000099010000000000 * X ^ 22 - 1010000000000 * X ^ 21 - 999999010000000000 * X ^ 20 - 1010000000000000000 * X ^ 19 + 9999999900000000 * X ^ 18 + 9899990100000000 * X ^ 17 + 999900000000 * X ^ 16 + 100990000000000 * X ^ 15 - 990100000000 * X ^ 14 - 100000000 * X ^ 13 - 100000000 * X ^ 12 - 9999010000 * X ^ 11 - 1000000 * X ^ 10 - 99999900 * X ^ 9 + 1000000 * X ^ 8 + 990001 * X ^ 7 + 101 * X ^ 6 + 101 * X ^ 5 + X ^ 4 + X ^ 3 + 101 * X ^ 2 + X + 1
  change s * _ = p
  have hexpand : s * ((X - 1) * (X + 1) * (10 * X - 1) * (X ^ 2 + 1) * (100 * X ^ 2 + 1) * (X ^ 4 + 1) : PowerSeries ℚ) =
      s - (10 : ℕ) • (s * X ^ 1) + (100 : ℕ) • (s * X ^ 2) -
        (1000 : ℕ) • (s * X ^ 3) - s * X ^ 8 + (10 : ℕ) • (s * X ^ 9) -
        (100 : ℕ) • (s * X ^ 10) + (1000 : ℕ) • (s * X ^ 11) := by
    simp only [nsmul_eq_mul]
    ring
  have hp : p = (100000000000000000000 : ℕ) • (X ^ 32) + (101000000000000000000 : ℕ) • (X ^ 30) + (1000000000000000000 : ℕ) • (X ^ 28) + (1010000000000000000 : ℕ) • (X ^ 27) - (10000000000000000 : ℕ) • (X ^ 26) - (9900000000000000 : ℕ) • (X ^ 25) - (100010001000000000000 : ℕ) • (X ^ 24) - (101000000000000 : ℕ) • (X ^ 23) - (101000099010000000000 : ℕ) • (X ^ 22) - (1010000000000 : ℕ) • (X ^ 21) - (999999010000000000 : ℕ) • (X ^ 20) - (1010000000000000000 : ℕ) • (X ^ 19) + (9999999900000000 : ℕ) • (X ^ 18) + (9899990100000000 : ℕ) • (X ^ 17) + (999900000000 : ℕ) • (X ^ 16) + (100990000000000 : ℕ) • (X ^ 15) - (990100000000 : ℕ) • (X ^ 14) - (100000000 : ℕ) • (X ^ 13) - (100000000 : ℕ) • (X ^ 12) - (9999010000 : ℕ) • (X ^ 11) - (1000000 : ℕ) • (X ^ 10) - (99999900 : ℕ) • (X ^ 9) + (1000000 : ℕ) • (X ^ 8) + (990001 : ℕ) • (X ^ 7) + (101 : ℕ) • (X ^ 6) + (101 : ℕ) • (X ^ 5) + X ^ 4 + X ^ 3 + (101 : ℕ) • (X ^ 2) + X + 1 := by
    dsimp [p]
    simp only [nsmul_eq_mul]
    ring
  apply h2 f p hr
  · intro n hn
    change coeff n (s * _) = coeff n p
    rw [hexpand, hp]
    simp only [map_add, map_sub, map_nsmul, coeff_mul_X_pow', s, coeff_mk,
      coeff_X_pow, coeff_X, coeff_one]
    interval_cases n <;> norm_num [f, h1, H1] 
  · intro n hn
    rw [hp]
    simp only [map_add, map_sub, map_nsmul, coeff_X_pow, coeff_X, coeff_one,
      nsmul_eq_mul]
    have hne (j : ℕ) (hj : j ≤ 32) : n ≠ j := by omega
    simp [hne]

end OMA.R_oeis_a284025_R1
