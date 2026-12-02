import OMAStatements.S_oeis_a279143
open OMA.S_oeis_a279143
namespace OMA.R_oeis_a279143_R1.Certificate
lemma reflect_x (code t : ℕ) (i j : ℤ) : cell code t (-i) j = cell code t i j := by
  induction t generalizing i j with
  | zero => simp [cell]
  | succ t ih =>
    simp only [cell]
    rw [show -i + 1 = -(i - 1) by ring, show -i - 1 = -(i + 1) by ring]
    rw [ih, ih, ih, ih, ih]
    congr 1
    omega
lemma swap (code t : ℕ) (i j : ℤ) : cell code t i j = cell code t j i := by
  induction t generalizing i j with
  | zero => simp [cell, and_comm]
  | succ t ih =>
    simp only [cell]
    rw [ih i j, ih (i+1) j, ih (i-1) j, ih i (j+1), ih i (j-1)]
    congr 1
    omega
lemma outside (t : ℕ) (i j : ℤ) (h : (t : ℤ) < |i| + |j|) :
    cell 137 t i j = decide (t % 2 = 1) := by
  induction t generalizing i j with
  | zero =>
    have h0 : ¬ (i = 0 ∧ j = 0) := by
      rintro ⟨rfl, rfl⟩
      norm_num at h
    simp [cell, h0]
  | succ t ih =>
    have hi1 : |i| ≤ |i+1|+1 := by
      have hh := abs_add_le (i+1) (-1)
      norm_num at hh
      exact hh
    have hi2 : |i| ≤ |i-1|+1 := by
      have hh := abs_add_le (i-1) 1
      norm_num at hh
      exact hh
    have hj1 : |j| ≤ |j+1|+1 := by
      have hh := abs_add_le (j+1) (-1)
      norm_num at hh
      exact hh
    have hj2 : |j| ≤ |j-1|+1 := by
      have hh := abs_add_le (j-1) 1
      norm_num at hh
      exact hh
    have h0 : (t : ℤ) < |i| + |j| := by omega
    have h1 : (t : ℤ) < |i+1| + |j| := by omega
    have h2 : (t : ℤ) < |i-1| + |j| := by omega
    have h3 : (t : ℤ) < |i| + |j+1| := by omega
    have h4 : (t : ℤ) < |i| + |j-1| := by omega
    simp only [cell, ih i j h0, ih (i+1) j h1, ih (i-1) j h2, ih i (j+1) h3, ih i (j-1) h4]
    have hm : t % 2 < 2 := Nat.mod_lt t (by decide)
    rcases (show t % 2 = 0 ∨ t % 2 = 1 by omega) with ht | ht
    · have ht' : (t+1)%2=1 := by omega
      simp [ht, ht']
    · have ht' : (t+1)%2=0 := by omega
      simp [ht, ht']
      decide
lemma reflect_y (code t : ℕ) (i j : ℤ) : cell code t i (-j) = cell code t i j := by
  rw [swap code t i (-j), reflect_x, swap]
lemma abs_x (code t : ℕ) (i j : ℤ) : cell code t |i| j = cell code t i j := by
  rcases le_total 0 i with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h, reflect_x]
lemma abs_y (code t : ℕ) (i j : ℤ) : cell code t i |j| = cell code t i j := by
  rcases le_total 0 j with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h, reflect_y]
lemma canonical (code t : ℕ) (i j : ℤ) :
    cell code t i j = cell code t (max |i| |j|) (min |i| |j|) := by
  rw [← abs_x code t i j, ← abs_y code t |i| j]
  rcases le_total |i| |j| with h | h
  · rw [max_eq_right h, min_eq_left h, swap]
  · rw [max_eq_left h, min_eq_right h]


private lemma value_0_0_0 : cell 137 0 0 0 = true := by
  with_reducible
    rw [cell]
    decide
private lemma value_1_0_0 : cell 137 1 0 0 = false := by
  with_reducible
    have q0 : cell 137 0 (0) (0) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_0_0_0
    have q1 : cell 137 0 (1) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 0 1 0 (by decide))
    have q2 : cell 137 0 (-1) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 0 1 0 (by decide))
    have q3 : cell 137 0 (0) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 0 1 0 (by decide))
    have q4 : cell 137 0 (0) (-1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 0 1 0 (by decide))
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_1_1_0 : cell 137 1 1 0 = false := by
  with_reducible
    have q0 : cell 137 0 (1) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 0 1 0 (by decide))
    have q1 : cell 137 0 (2) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 0 2 0 (by decide))
    have q2 : cell 137 0 (0) (0) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_0_0_0
    have q3 : cell 137 0 (1) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 0 1 1 (by decide))
    have q4 : cell 137 0 (1) (-1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 0 1 1 (by decide))
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_2_0_0 : cell 137 2 0 0 = true := by
  with_reducible
    have q0 : cell 137 1 (0) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_1_0_0
    have q1 : cell 137 1 (1) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_1_1_0
    have q2 : cell 137 1 (-1) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_1_1_0
    have q3 : cell 137 1 (0) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_1_1_0
    have q4 : cell 137 1 (0) (-1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_1_1_0
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_2_1_0 : cell 137 2 1 0 = false := by
  with_reducible
    have q0 : cell 137 1 (1) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_1_1_0
    have q1 : cell 137 1 (2) (0) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 1 2 0 (by decide))
    have q2 : cell 137 1 (0) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_1_0_0
    have q3 : cell 137 1 (1) (1) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 1 1 1 (by decide))
    have q4 : cell 137 1 (1) (-1) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 1 1 1 (by decide))
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_2_1_1 : cell 137 2 1 1 = false := by
  with_reducible
    have q0 : cell 137 1 (1) (1) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 1 1 1 (by decide))
    have q1 : cell 137 1 (2) (1) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 1 2 1 (by decide))
    have q2 : cell 137 1 (0) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_1_1_0
    have q3 : cell 137 1 (1) (2) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 1 2 1 (by decide))
    have q4 : cell 137 1 (1) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_1_1_0
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_2_2_0 : cell 137 2 2 0 = true := by
  with_reducible
    have q0 : cell 137 1 (2) (0) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 1 2 0 (by decide))
    have q1 : cell 137 1 (3) (0) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 1 3 0 (by decide))
    have q2 : cell 137 1 (1) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_1_1_0
    have q3 : cell 137 1 (2) (1) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 1 2 1 (by decide))
    have q4 : cell 137 1 (2) (-1) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 1 2 1 (by decide))
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_3_0_0 : cell 137 3 0 0 = false := by
  with_reducible
    have q0 : cell 137 2 (0) (0) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_2_0_0
    have q1 : cell 137 2 (1) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_2_1_0
    have q2 : cell 137 2 (-1) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_2_1_0
    have q3 : cell 137 2 (0) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_2_1_0
    have q4 : cell 137 2 (0) (-1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_2_1_0
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_3_1_0 : cell 137 3 1 0 = false := by
  with_reducible
    have q0 : cell 137 2 (1) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_2_1_0
    have q1 : cell 137 2 (2) (0) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_2_2_0
    have q2 : cell 137 2 (0) (0) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_2_0_0
    have q3 : cell 137 2 (1) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_2_1_1
    have q4 : cell 137 2 (1) (-1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_2_1_1
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_3_1_1 : cell 137 3 1 1 = true := by
  with_reducible
    have q0 : cell 137 2 (1) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_2_1_1
    have q1 : cell 137 2 (2) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 2 2 1 (by decide))
    have q2 : cell 137 2 (0) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_2_1_0
    have q3 : cell 137 2 (1) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 2 2 1 (by decide))
    have q4 : cell 137 2 (1) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_2_1_0
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_3_2_0 : cell 137 3 2 0 = false := by
  with_reducible
    have q0 : cell 137 2 (2) (0) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_2_2_0
    have q1 : cell 137 2 (3) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 2 3 0 (by decide))
    have q2 : cell 137 2 (1) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_2_1_0
    have q3 : cell 137 2 (2) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 2 2 1 (by decide))
    have q4 : cell 137 2 (2) (-1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 2 2 1 (by decide))
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_3_2_1 : cell 137 3 2 1 = false := by
  with_reducible
    have q0 : cell 137 2 (2) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 2 2 1 (by decide))
    have q1 : cell 137 2 (3) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 2 3 1 (by decide))
    have q2 : cell 137 2 (1) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_2_1_1
    have q3 : cell 137 2 (2) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 2 2 2 (by decide))
    have q4 : cell 137 2 (2) (0) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_2_2_0
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_3_3_0 : cell 137 3 3 0 = false := by
  with_reducible
    have q0 : cell 137 2 (3) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 2 3 0 (by decide))
    have q1 : cell 137 2 (4) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 2 4 0 (by decide))
    have q2 : cell 137 2 (2) (0) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_2_2_0
    have q3 : cell 137 2 (3) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 2 3 1 (by decide))
    have q4 : cell 137 2 (3) (-1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 2 3 1 (by decide))
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_4_0_0 : cell 137 4 0 0 = true := by
  with_reducible
    have q0 : cell 137 3 (0) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_3_0_0
    have q1 : cell 137 3 (1) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_3_1_0
    have q2 : cell 137 3 (-1) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_3_1_0
    have q3 : cell 137 3 (0) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_3_1_0
    have q4 : cell 137 3 (0) (-1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_3_1_0
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_4_1_0 : cell 137 4 1 0 = false := by
  with_reducible
    have q0 : cell 137 3 (1) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_3_1_0
    have q1 : cell 137 3 (2) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_3_2_0
    have q2 : cell 137 3 (0) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_3_0_0
    have q3 : cell 137 3 (1) (1) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_3_1_1
    have q4 : cell 137 3 (1) (-1) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_3_1_1
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_4_1_1 : cell 137 4 1 1 = false := by
  with_reducible
    have q0 : cell 137 3 (1) (1) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_3_1_1
    have q1 : cell 137 3 (2) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_3_2_1
    have q2 : cell 137 3 (0) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_3_1_0
    have q3 : cell 137 3 (1) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_3_2_1
    have q4 : cell 137 3 (1) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_3_1_0
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_4_2_0 : cell 137 4 2 0 = true := by
  with_reducible
    have q0 : cell 137 3 (2) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_3_2_0
    have q1 : cell 137 3 (3) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_3_3_0
    have q2 : cell 137 3 (1) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_3_1_0
    have q3 : cell 137 3 (2) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_3_2_1
    have q4 : cell 137 3 (2) (-1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_3_2_1
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_4_2_1 : cell 137 4 2 1 = false := by
  with_reducible
    have q0 : cell 137 3 (2) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_3_2_1
    have q1 : cell 137 3 (3) (1) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 3 3 1 (by decide))
    have q2 : cell 137 3 (1) (1) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_3_1_1
    have q3 : cell 137 3 (2) (2) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 3 2 2 (by decide))
    have q4 : cell 137 3 (2) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_3_2_0
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_4_2_2 : cell 137 4 2 2 = false := by
  with_reducible
    have q0 : cell 137 3 (2) (2) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 3 2 2 (by decide))
    have q1 : cell 137 3 (3) (2) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 3 3 2 (by decide))
    have q2 : cell 137 3 (1) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_3_2_1
    have q3 : cell 137 3 (2) (3) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 3 3 2 (by decide))
    have q4 : cell 137 3 (2) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_3_2_1
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_4_3_0 : cell 137 4 3 0 = false := by
  with_reducible
    have q0 : cell 137 3 (3) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_3_3_0
    have q1 : cell 137 3 (4) (0) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 3 4 0 (by decide))
    have q2 : cell 137 3 (2) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_3_2_0
    have q3 : cell 137 3 (3) (1) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 3 3 1 (by decide))
    have q4 : cell 137 3 (3) (-1) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 3 3 1 (by decide))
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_4_3_1 : cell 137 4 3 1 = false := by
  with_reducible
    have q0 : cell 137 3 (3) (1) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 3 3 1 (by decide))
    have q1 : cell 137 3 (4) (1) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 3 4 1 (by decide))
    have q2 : cell 137 3 (2) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_3_2_1
    have q3 : cell 137 3 (3) (2) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 3 3 2 (by decide))
    have q4 : cell 137 3 (3) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_3_3_0
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_4_4_0 : cell 137 4 4 0 = true := by
  with_reducible
    have q0 : cell 137 3 (4) (0) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 3 4 0 (by decide))
    have q1 : cell 137 3 (5) (0) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 3 5 0 (by decide))
    have q2 : cell 137 3 (3) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_3_3_0
    have q3 : cell 137 3 (4) (1) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 3 4 1 (by decide))
    have q4 : cell 137 3 (4) (-1) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 3 4 1 (by decide))
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_5_0_0 : cell 137 5 0 0 = false := by
  with_reducible
    have q0 : cell 137 4 (0) (0) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_4_0_0
    have q1 : cell 137 4 (1) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_4_1_0
    have q2 : cell 137 4 (-1) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_4_1_0
    have q3 : cell 137 4 (0) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_4_1_0
    have q4 : cell 137 4 (0) (-1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_4_1_0
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_5_1_0 : cell 137 5 1 0 = false := by
  with_reducible
    have q0 : cell 137 4 (1) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_4_1_0
    have q1 : cell 137 4 (2) (0) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_4_2_0
    have q2 : cell 137 4 (0) (0) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_4_0_0
    have q3 : cell 137 4 (1) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_4_1_1
    have q4 : cell 137 4 (1) (-1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_4_1_1
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_5_1_1 : cell 137 5 1 1 = true := by
  with_reducible
    have q0 : cell 137 4 (1) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_4_1_1
    have q1 : cell 137 4 (2) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_4_2_1
    have q2 : cell 137 4 (0) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_4_1_0
    have q3 : cell 137 4 (1) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_4_2_1
    have q4 : cell 137 4 (1) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_4_1_0
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_5_2_0 : cell 137 5 2 0 = false := by
  with_reducible
    have q0 : cell 137 4 (2) (0) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_4_2_0
    have q1 : cell 137 4 (3) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_4_3_0
    have q2 : cell 137 4 (1) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_4_1_0
    have q3 : cell 137 4 (2) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_4_2_1
    have q4 : cell 137 4 (2) (-1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_4_2_1
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_5_2_1 : cell 137 5 2 1 = false := by
  with_reducible
    have q0 : cell 137 4 (2) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_4_2_1
    have q1 : cell 137 4 (3) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_4_3_1
    have q2 : cell 137 4 (1) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_4_1_1
    have q3 : cell 137 4 (2) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_4_2_2
    have q4 : cell 137 4 (2) (0) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_4_2_0
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_5_2_2 : cell 137 5 2 2 = true := by
  with_reducible
    have q0 : cell 137 4 (2) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_4_2_2
    have q1 : cell 137 4 (3) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 4 3 2 (by decide))
    have q2 : cell 137 4 (1) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_4_2_1
    have q3 : cell 137 4 (2) (3) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 4 3 2 (by decide))
    have q4 : cell 137 4 (2) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_4_2_1
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_5_3_0 : cell 137 5 3 0 = false := by
  with_reducible
    have q0 : cell 137 4 (3) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_4_3_0
    have q1 : cell 137 4 (4) (0) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_4_4_0
    have q2 : cell 137 4 (2) (0) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_4_2_0
    have q3 : cell 137 4 (3) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_4_3_1
    have q4 : cell 137 4 (3) (-1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_4_3_1
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_5_3_1 : cell 137 5 3 1 = true := by
  with_reducible
    have q0 : cell 137 4 (3) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_4_3_1
    have q1 : cell 137 4 (4) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 4 4 1 (by decide))
    have q2 : cell 137 4 (2) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_4_2_1
    have q3 : cell 137 4 (3) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 4 3 2 (by decide))
    have q4 : cell 137 4 (3) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_4_3_0
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_5_3_2 : cell 137 5 3 2 = true := by
  with_reducible
    have q0 : cell 137 4 (3) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 4 3 2 (by decide))
    have q1 : cell 137 4 (4) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 4 4 2 (by decide))
    have q2 : cell 137 4 (2) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_4_2_2
    have q3 : cell 137 4 (3) (3) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 4 3 3 (by decide))
    have q4 : cell 137 4 (3) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_4_3_1
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_5_4_0 : cell 137 5 4 0 = false := by
  with_reducible
    have q0 : cell 137 4 (4) (0) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_4_4_0
    have q1 : cell 137 4 (5) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 4 5 0 (by decide))
    have q2 : cell 137 4 (3) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_4_3_0
    have q3 : cell 137 4 (4) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 4 4 1 (by decide))
    have q4 : cell 137 4 (4) (-1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 4 4 1 (by decide))
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_5_4_1 : cell 137 5 4 1 = false := by
  with_reducible
    have q0 : cell 137 4 (4) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 4 4 1 (by decide))
    have q1 : cell 137 4 (5) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 4 5 1 (by decide))
    have q2 : cell 137 4 (3) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_4_3_1
    have q3 : cell 137 4 (4) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 4 4 2 (by decide))
    have q4 : cell 137 4 (4) (0) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_4_4_0
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_5_5_0 : cell 137 5 5 0 = false := by
  with_reducible
    have q0 : cell 137 4 (5) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 4 5 0 (by decide))
    have q1 : cell 137 4 (6) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 4 6 0 (by decide))
    have q2 : cell 137 4 (4) (0) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_4_4_0
    have q3 : cell 137 4 (5) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 4 5 1 (by decide))
    have q4 : cell 137 4 (5) (-1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 4 5 1 (by decide))
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_6_0_0 : cell 137 6 0 0 = true := by
  with_reducible
    have q0 : cell 137 5 (0) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_5_0_0
    have q1 : cell 137 5 (1) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_5_1_0
    have q2 : cell 137 5 (-1) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_5_1_0
    have q3 : cell 137 5 (0) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_5_1_0
    have q4 : cell 137 5 (0) (-1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_5_1_0
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_6_1_0 : cell 137 6 1 0 = false := by
  with_reducible
    have q0 : cell 137 5 (1) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_5_1_0
    have q1 : cell 137 5 (2) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_5_2_0
    have q2 : cell 137 5 (0) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_5_0_0
    have q3 : cell 137 5 (1) (1) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_5_1_1
    have q4 : cell 137 5 (1) (-1) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_5_1_1
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_6_1_1 : cell 137 6 1 1 = false := by
  with_reducible
    have q0 : cell 137 5 (1) (1) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_5_1_1
    have q1 : cell 137 5 (2) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_5_2_1
    have q2 : cell 137 5 (0) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_5_1_0
    have q3 : cell 137 5 (1) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_5_2_1
    have q4 : cell 137 5 (1) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_5_1_0
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_6_2_0 : cell 137 6 2 0 = true := by
  with_reducible
    have q0 : cell 137 5 (2) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_5_2_0
    have q1 : cell 137 5 (3) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_5_3_0
    have q2 : cell 137 5 (1) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_5_1_0
    have q3 : cell 137 5 (2) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_5_2_1
    have q4 : cell 137 5 (2) (-1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_5_2_1
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_6_2_1 : cell 137 6 2 1 = false := by
  with_reducible
    have q0 : cell 137 5 (2) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_5_2_1
    have q1 : cell 137 5 (3) (1) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_5_3_1
    have q2 : cell 137 5 (1) (1) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_5_1_1
    have q3 : cell 137 5 (2) (2) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_5_2_2
    have q4 : cell 137 5 (2) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_5_2_0
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_6_2_2 : cell 137 6 2 2 = false := by
  with_reducible
    have q0 : cell 137 5 (2) (2) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_5_2_2
    have q1 : cell 137 5 (3) (2) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_5_3_2
    have q2 : cell 137 5 (1) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_5_2_1
    have q3 : cell 137 5 (2) (3) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_5_3_2
    have q4 : cell 137 5 (2) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_5_2_1
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_6_3_0 : cell 137 6 3 0 = false := by
  with_reducible
    have q0 : cell 137 5 (3) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_5_3_0
    have q1 : cell 137 5 (4) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_5_4_0
    have q2 : cell 137 5 (2) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_5_2_0
    have q3 : cell 137 5 (3) (1) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_5_3_1
    have q4 : cell 137 5 (3) (-1) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_5_3_1
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_6_3_1 : cell 137 6 3 1 = true := by
  with_reducible
    have q0 : cell 137 5 (3) (1) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_5_3_1
    have q1 : cell 137 5 (4) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_5_4_1
    have q2 : cell 137 5 (2) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_5_2_1
    have q3 : cell 137 5 (3) (2) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_5_3_2
    have q4 : cell 137 5 (3) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_5_3_0
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_6_3_2 : cell 137 6 3 2 = false := by
  with_reducible
    have q0 : cell 137 5 (3) (2) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_5_3_2
    have q1 : cell 137 5 (4) (2) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 5 4 2 (by decide))
    have q2 : cell 137 5 (2) (2) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_5_2_2
    have q3 : cell 137 5 (3) (3) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 5 3 3 (by decide))
    have q4 : cell 137 5 (3) (1) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_5_3_1
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_6_3_3 : cell 137 6 3 3 = false := by
  with_reducible
    have q0 : cell 137 5 (3) (3) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 5 3 3 (by decide))
    have q1 : cell 137 5 (4) (3) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 5 4 3 (by decide))
    have q2 : cell 137 5 (2) (3) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_5_3_2
    have q3 : cell 137 5 (3) (4) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 5 4 3 (by decide))
    have q4 : cell 137 5 (3) (2) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_5_3_2
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_6_4_0 : cell 137 6 4 0 = true := by
  with_reducible
    have q0 : cell 137 5 (4) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_5_4_0
    have q1 : cell 137 5 (5) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_5_5_0
    have q2 : cell 137 5 (3) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_5_3_0
    have q3 : cell 137 5 (4) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_5_4_1
    have q4 : cell 137 5 (4) (-1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_5_4_1
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_6_4_1 : cell 137 6 4 1 = false := by
  with_reducible
    have q0 : cell 137 5 (4) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_5_4_1
    have q1 : cell 137 5 (5) (1) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 5 5 1 (by decide))
    have q2 : cell 137 5 (3) (1) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_5_3_1
    have q3 : cell 137 5 (4) (2) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 5 4 2 (by decide))
    have q4 : cell 137 5 (4) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_5_4_0
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_6_4_2 : cell 137 6 4 2 = true := by
  with_reducible
    have q0 : cell 137 5 (4) (2) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 5 4 2 (by decide))
    have q1 : cell 137 5 (5) (2) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 5 5 2 (by decide))
    have q2 : cell 137 5 (3) (2) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_5_3_2
    have q3 : cell 137 5 (4) (3) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 5 4 3 (by decide))
    have q4 : cell 137 5 (4) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_5_4_1
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_6_5_0 : cell 137 6 5 0 = false := by
  with_reducible
    have q0 : cell 137 5 (5) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_5_5_0
    have q1 : cell 137 5 (6) (0) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 5 6 0 (by decide))
    have q2 : cell 137 5 (4) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_5_4_0
    have q3 : cell 137 5 (5) (1) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 5 5 1 (by decide))
    have q4 : cell 137 5 (5) (-1) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 5 5 1 (by decide))
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_6_5_1 : cell 137 6 5 1 = false := by
  with_reducible
    have q0 : cell 137 5 (5) (1) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 5 5 1 (by decide))
    have q1 : cell 137 5 (6) (1) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 5 6 1 (by decide))
    have q2 : cell 137 5 (4) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_5_4_1
    have q3 : cell 137 5 (5) (2) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 5 5 2 (by decide))
    have q4 : cell 137 5 (5) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_5_5_0
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_6_6_0 : cell 137 6 6 0 = true := by
  with_reducible
    have q0 : cell 137 5 (6) (0) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 5 6 0 (by decide))
    have q1 : cell 137 5 (7) (0) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 5 7 0 (by decide))
    have q2 : cell 137 5 (5) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_5_5_0
    have q3 : cell 137 5 (6) (1) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 5 6 1 (by decide))
    have q4 : cell 137 5 (6) (-1) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 5 6 1 (by decide))
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_7_0_0 : cell 137 7 0 0 = false := by
  with_reducible
    have q0 : cell 137 6 (0) (0) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_6_0_0
    have q1 : cell 137 6 (1) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_6_1_0
    have q2 : cell 137 6 (-1) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_6_1_0
    have q3 : cell 137 6 (0) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_6_1_0
    have q4 : cell 137 6 (0) (-1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_6_1_0
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_7_1_0 : cell 137 7 1 0 = false := by
  with_reducible
    have q0 : cell 137 6 (1) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_6_1_0
    have q1 : cell 137 6 (2) (0) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_6_2_0
    have q2 : cell 137 6 (0) (0) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_6_0_0
    have q3 : cell 137 6 (1) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_6_1_1
    have q4 : cell 137 6 (1) (-1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_6_1_1
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_7_1_1 : cell 137 7 1 1 = true := by
  with_reducible
    have q0 : cell 137 6 (1) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_6_1_1
    have q1 : cell 137 6 (2) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_6_2_1
    have q2 : cell 137 6 (0) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_6_1_0
    have q3 : cell 137 6 (1) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_6_2_1
    have q4 : cell 137 6 (1) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_6_1_0
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_7_2_0 : cell 137 7 2 0 = false := by
  with_reducible
    have q0 : cell 137 6 (2) (0) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_6_2_0
    have q1 : cell 137 6 (3) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_6_3_0
    have q2 : cell 137 6 (1) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_6_1_0
    have q3 : cell 137 6 (2) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_6_2_1
    have q4 : cell 137 6 (2) (-1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_6_2_1
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_7_2_1 : cell 137 7 2 1 = false := by
  with_reducible
    have q0 : cell 137 6 (2) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_6_2_1
    have q1 : cell 137 6 (3) (1) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_6_3_1
    have q2 : cell 137 6 (1) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_6_1_1
    have q3 : cell 137 6 (2) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_6_2_2
    have q4 : cell 137 6 (2) (0) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_6_2_0
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_7_2_2 : cell 137 7 2 2 = true := by
  with_reducible
    have q0 : cell 137 6 (2) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_6_2_2
    have q1 : cell 137 6 (3) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_6_3_2
    have q2 : cell 137 6 (1) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_6_2_1
    have q3 : cell 137 6 (2) (3) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_6_3_2
    have q4 : cell 137 6 (2) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_6_2_1
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_7_3_0 : cell 137 7 3 0 = false := by
  with_reducible
    have q0 : cell 137 6 (3) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_6_3_0
    have q1 : cell 137 6 (4) (0) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_6_4_0
    have q2 : cell 137 6 (2) (0) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_6_2_0
    have q3 : cell 137 6 (3) (1) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_6_3_1
    have q4 : cell 137 6 (3) (-1) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_6_3_1
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_7_3_1 : cell 137 7 3 1 = false := by
  with_reducible
    have q0 : cell 137 6 (3) (1) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_6_3_1
    have q1 : cell 137 6 (4) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_6_4_1
    have q2 : cell 137 6 (2) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_6_2_1
    have q3 : cell 137 6 (3) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_6_3_2
    have q4 : cell 137 6 (3) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_6_3_0
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_7_3_2 : cell 137 7 3 2 = false := by
  with_reducible
    have q0 : cell 137 6 (3) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_6_3_2
    have q1 : cell 137 6 (4) (2) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_6_4_2
    have q2 : cell 137 6 (2) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_6_2_2
    have q3 : cell 137 6 (3) (3) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_6_3_3
    have q4 : cell 137 6 (3) (1) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_6_3_1
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_7_3_3 : cell 137 7 3 3 = true := by
  with_reducible
    have q0 : cell 137 6 (3) (3) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_6_3_3
    have q1 : cell 137 6 (4) (3) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 6 4 3 (by decide))
    have q2 : cell 137 6 (2) (3) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_6_3_2
    have q3 : cell 137 6 (3) (4) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 6 4 3 (by decide))
    have q4 : cell 137 6 (3) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_6_3_2
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_7_4_0 : cell 137 7 4 0 = false := by
  with_reducible
    have q0 : cell 137 6 (4) (0) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_6_4_0
    have q1 : cell 137 6 (5) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_6_5_0
    have q2 : cell 137 6 (3) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_6_3_0
    have q3 : cell 137 6 (4) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_6_4_1
    have q4 : cell 137 6 (4) (-1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_6_4_1
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_7_4_1 : cell 137 7 4 1 = false := by
  with_reducible
    have q0 : cell 137 6 (4) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_6_4_1
    have q1 : cell 137 6 (5) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_6_5_1
    have q2 : cell 137 6 (3) (1) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_6_3_1
    have q3 : cell 137 6 (4) (2) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_6_4_2
    have q4 : cell 137 6 (4) (0) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_6_4_0
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_7_4_2 : cell 137 7 4 2 = false := by
  with_reducible
    have q0 : cell 137 6 (4) (2) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_6_4_2
    have q1 : cell 137 6 (5) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 6 5 2 (by decide))
    have q2 : cell 137 6 (3) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_6_3_2
    have q3 : cell 137 6 (4) (3) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 6 4 3 (by decide))
    have q4 : cell 137 6 (4) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_6_4_1
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_7_4_3 : cell 137 7 4 3 = false := by
  with_reducible
    have q0 : cell 137 6 (4) (3) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 6 4 3 (by decide))
    have q1 : cell 137 6 (5) (3) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 6 5 3 (by decide))
    have q2 : cell 137 6 (3) (3) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_6_3_3
    have q3 : cell 137 6 (4) (4) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 6 4 4 (by decide))
    have q4 : cell 137 6 (4) (2) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_6_4_2
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_7_5_0 : cell 137 7 5 0 = false := by
  with_reducible
    have q0 : cell 137 6 (5) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_6_5_0
    have q1 : cell 137 6 (6) (0) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_6_6_0
    have q2 : cell 137 6 (4) (0) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_6_4_0
    have q3 : cell 137 6 (5) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_6_5_1
    have q4 : cell 137 6 (5) (-1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_6_5_1
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_7_5_1 : cell 137 7 5 1 = true := by
  with_reducible
    have q0 : cell 137 6 (5) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_6_5_1
    have q1 : cell 137 6 (6) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 6 6 1 (by decide))
    have q2 : cell 137 6 (4) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_6_4_1
    have q3 : cell 137 6 (5) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 6 5 2 (by decide))
    have q4 : cell 137 6 (5) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_6_5_0
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_7_5_2 : cell 137 7 5 2 = false := by
  with_reducible
    have q0 : cell 137 6 (5) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 6 5 2 (by decide))
    have q1 : cell 137 6 (6) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 6 6 2 (by decide))
    have q2 : cell 137 6 (4) (2) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_6_4_2
    have q3 : cell 137 6 (5) (3) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 6 5 3 (by decide))
    have q4 : cell 137 6 (5) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_6_5_1
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_7_6_0 : cell 137 7 6 0 = false := by
  with_reducible
    have q0 : cell 137 6 (6) (0) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_6_6_0
    have q1 : cell 137 6 (7) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 6 7 0 (by decide))
    have q2 : cell 137 6 (5) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_6_5_0
    have q3 : cell 137 6 (6) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 6 6 1 (by decide))
    have q4 : cell 137 6 (6) (-1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 6 6 1 (by decide))
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_7_6_1 : cell 137 7 6 1 = false := by
  with_reducible
    have q0 : cell 137 6 (6) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 6 6 1 (by decide))
    have q1 : cell 137 6 (7) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 6 7 1 (by decide))
    have q2 : cell 137 6 (5) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_6_5_1
    have q3 : cell 137 6 (6) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 6 6 2 (by decide))
    have q4 : cell 137 6 (6) (0) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_6_6_0
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_7_7_0 : cell 137 7 7 0 = false := by
  with_reducible
    have q0 : cell 137 6 (7) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 6 7 0 (by decide))
    have q1 : cell 137 6 (8) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 6 8 0 (by decide))
    have q2 : cell 137 6 (6) (0) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_6_6_0
    have q3 : cell 137 6 (7) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 6 7 1 (by decide))
    have q4 : cell 137 6 (7) (-1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 6 7 1 (by decide))
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_8_0_0 : cell 137 8 0 0 = true := by
  with_reducible
    have q0 : cell 137 7 (0) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_7_0_0
    have q1 : cell 137 7 (1) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_7_1_0
    have q2 : cell 137 7 (-1) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_7_1_0
    have q3 : cell 137 7 (0) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_7_1_0
    have q4 : cell 137 7 (0) (-1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_7_1_0
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_8_1_0 : cell 137 8 1 0 = false := by
  with_reducible
    have q0 : cell 137 7 (1) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_7_1_0
    have q1 : cell 137 7 (2) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_7_2_0
    have q2 : cell 137 7 (0) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_7_0_0
    have q3 : cell 137 7 (1) (1) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_7_1_1
    have q4 : cell 137 7 (1) (-1) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_7_1_1
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_8_1_1 : cell 137 8 1 1 = false := by
  with_reducible
    have q0 : cell 137 7 (1) (1) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_7_1_1
    have q1 : cell 137 7 (2) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_7_2_1
    have q2 : cell 137 7 (0) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_7_1_0
    have q3 : cell 137 7 (1) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_7_2_1
    have q4 : cell 137 7 (1) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_7_1_0
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_8_2_0 : cell 137 8 2 0 = true := by
  with_reducible
    have q0 : cell 137 7 (2) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_7_2_0
    have q1 : cell 137 7 (3) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_7_3_0
    have q2 : cell 137 7 (1) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_7_1_0
    have q3 : cell 137 7 (2) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_7_2_1
    have q4 : cell 137 7 (2) (-1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_7_2_1
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_8_2_1 : cell 137 8 2 1 = false := by
  with_reducible
    have q0 : cell 137 7 (2) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_7_2_1
    have q1 : cell 137 7 (3) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_7_3_1
    have q2 : cell 137 7 (1) (1) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_7_1_1
    have q3 : cell 137 7 (2) (2) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_7_2_2
    have q4 : cell 137 7 (2) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_7_2_0
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_8_2_2 : cell 137 8 2 2 = false := by
  with_reducible
    have q0 : cell 137 7 (2) (2) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_7_2_2
    have q1 : cell 137 7 (3) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_7_3_2
    have q2 : cell 137 7 (1) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_7_2_1
    have q3 : cell 137 7 (2) (3) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_7_3_2
    have q4 : cell 137 7 (2) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_7_2_1
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_8_3_0 : cell 137 8 3 0 = true := by
  with_reducible
    have q0 : cell 137 7 (3) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_7_3_0
    have q1 : cell 137 7 (4) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_7_4_0
    have q2 : cell 137 7 (2) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_7_2_0
    have q3 : cell 137 7 (3) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_7_3_1
    have q4 : cell 137 7 (3) (-1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_7_3_1
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_8_3_1 : cell 137 8 3 1 = true := by
  with_reducible
    have q0 : cell 137 7 (3) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_7_3_1
    have q1 : cell 137 7 (4) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_7_4_1
    have q2 : cell 137 7 (2) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_7_2_1
    have q3 : cell 137 7 (3) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_7_3_2
    have q4 : cell 137 7 (3) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_7_3_0
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_8_3_2 : cell 137 8 3 2 = false := by
  with_reducible
    have q0 : cell 137 7 (3) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_7_3_2
    have q1 : cell 137 7 (4) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_7_4_2
    have q2 : cell 137 7 (2) (2) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_7_2_2
    have q3 : cell 137 7 (3) (3) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_7_3_3
    have q4 : cell 137 7 (3) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_7_3_1
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_8_3_3 : cell 137 8 3 3 = false := by
  with_reducible
    have q0 : cell 137 7 (3) (3) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_7_3_3
    have q1 : cell 137 7 (4) (3) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_7_4_3
    have q2 : cell 137 7 (2) (3) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_7_3_2
    have q3 : cell 137 7 (3) (4) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_7_4_3
    have q4 : cell 137 7 (3) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_7_3_2
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_8_4_0 : cell 137 8 4 0 = true := by
  with_reducible
    have q0 : cell 137 7 (4) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_7_4_0
    have q1 : cell 137 7 (5) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_7_5_0
    have q2 : cell 137 7 (3) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_7_3_0
    have q3 : cell 137 7 (4) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_7_4_1
    have q4 : cell 137 7 (4) (-1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_7_4_1
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_8_4_1 : cell 137 8 4 1 = false := by
  with_reducible
    have q0 : cell 137 7 (4) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_7_4_1
    have q1 : cell 137 7 (5) (1) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_7_5_1
    have q2 : cell 137 7 (3) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_7_3_1
    have q3 : cell 137 7 (4) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_7_4_2
    have q4 : cell 137 7 (4) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_7_4_0
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_8_4_2 : cell 137 8 4 2 = true := by
  with_reducible
    have q0 : cell 137 7 (4) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_7_4_2
    have q1 : cell 137 7 (5) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_7_5_2
    have q2 : cell 137 7 (3) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_7_3_2
    have q3 : cell 137 7 (4) (3) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_7_4_3
    have q4 : cell 137 7 (4) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_7_4_1
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_8_4_3 : cell 137 8 4 3 = false := by
  with_reducible
    have q0 : cell 137 7 (4) (3) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_7_4_3
    have q1 : cell 137 7 (5) (3) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 7 5 3 (by decide))
    have q2 : cell 137 7 (3) (3) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_7_3_3
    have q3 : cell 137 7 (4) (4) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 7 4 4 (by decide))
    have q4 : cell 137 7 (4) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_7_4_2
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_8_4_4 : cell 137 8 4 4 = false := by
  with_reducible
    have q0 : cell 137 7 (4) (4) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 7 4 4 (by decide))
    have q1 : cell 137 7 (5) (4) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 7 5 4 (by decide))
    have q2 : cell 137 7 (3) (4) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_7_4_3
    have q3 : cell 137 7 (4) (5) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 7 5 4 (by decide))
    have q4 : cell 137 7 (4) (3) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_7_4_3
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_8_5_0 : cell 137 8 5 0 = false := by
  with_reducible
    have q0 : cell 137 7 (5) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_7_5_0
    have q1 : cell 137 7 (6) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_7_6_0
    have q2 : cell 137 7 (4) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_7_4_0
    have q3 : cell 137 7 (5) (1) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_7_5_1
    have q4 : cell 137 7 (5) (-1) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_7_5_1
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_8_5_1 : cell 137 8 5 1 = false := by
  with_reducible
    have q0 : cell 137 7 (5) (1) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_7_5_1
    have q1 : cell 137 7 (6) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_7_6_1
    have q2 : cell 137 7 (4) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_7_4_1
    have q3 : cell 137 7 (5) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_7_5_2
    have q4 : cell 137 7 (5) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_7_5_0
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_8_5_2 : cell 137 8 5 2 = false := by
  with_reducible
    have q0 : cell 137 7 (5) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_7_5_2
    have q1 : cell 137 7 (6) (2) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 7 6 2 (by decide))
    have q2 : cell 137 7 (4) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_7_4_2
    have q3 : cell 137 7 (5) (3) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 7 5 3 (by decide))
    have q4 : cell 137 7 (5) (1) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_7_5_1
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_8_5_3 : cell 137 8 5 3 = false := by
  with_reducible
    have q0 : cell 137 7 (5) (3) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 7 5 3 (by decide))
    have q1 : cell 137 7 (6) (3) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 7 6 3 (by decide))
    have q2 : cell 137 7 (4) (3) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_7_4_3
    have q3 : cell 137 7 (5) (4) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 7 5 4 (by decide))
    have q4 : cell 137 7 (5) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_7_5_2
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_8_6_0 : cell 137 8 6 0 = true := by
  with_reducible
    have q0 : cell 137 7 (6) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_7_6_0
    have q1 : cell 137 7 (7) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_7_7_0
    have q2 : cell 137 7 (5) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_7_5_0
    have q3 : cell 137 7 (6) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_7_6_1
    have q4 : cell 137 7 (6) (-1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_7_6_1
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_8_6_1 : cell 137 8 6 1 = false := by
  with_reducible
    have q0 : cell 137 7 (6) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_7_6_1
    have q1 : cell 137 7 (7) (1) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 7 7 1 (by decide))
    have q2 : cell 137 7 (5) (1) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_7_5_1
    have q3 : cell 137 7 (6) (2) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 7 6 2 (by decide))
    have q4 : cell 137 7 (6) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_7_6_0
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_8_6_2 : cell 137 8 6 2 = false := by
  with_reducible
    have q0 : cell 137 7 (6) (2) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 7 6 2 (by decide))
    have q1 : cell 137 7 (7) (2) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 7 7 2 (by decide))
    have q2 : cell 137 7 (5) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_7_5_2
    have q3 : cell 137 7 (6) (3) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 7 6 3 (by decide))
    have q4 : cell 137 7 (6) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_7_6_1
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_8_7_0 : cell 137 8 7 0 = false := by
  with_reducible
    have q0 : cell 137 7 (7) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_7_7_0
    have q1 : cell 137 7 (8) (0) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 7 8 0 (by decide))
    have q2 : cell 137 7 (6) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_7_6_0
    have q3 : cell 137 7 (7) (1) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 7 7 1 (by decide))
    have q4 : cell 137 7 (7) (-1) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 7 7 1 (by decide))
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_8_7_1 : cell 137 8 7 1 = false := by
  with_reducible
    have q0 : cell 137 7 (7) (1) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 7 7 1 (by decide))
    have q1 : cell 137 7 (8) (1) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 7 8 1 (by decide))
    have q2 : cell 137 7 (6) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_7_6_1
    have q3 : cell 137 7 (7) (2) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 7 7 2 (by decide))
    have q4 : cell 137 7 (7) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_7_7_0
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_8_8_0 : cell 137 8 8 0 = true := by
  with_reducible
    have q0 : cell 137 7 (8) (0) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 7 8 0 (by decide))
    have q1 : cell 137 7 (9) (0) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 7 9 0 (by decide))
    have q2 : cell 137 7 (7) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_7_7_0
    have q3 : cell 137 7 (8) (1) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 7 8 1 (by decide))
    have q4 : cell 137 7 (8) (-1) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 7 8 1 (by decide))
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_9_0_0 : cell 137 9 0 0 = false := by
  with_reducible
    have q0 : cell 137 8 (0) (0) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_8_0_0
    have q1 : cell 137 8 (1) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_8_1_0
    have q2 : cell 137 8 (-1) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_8_1_0
    have q3 : cell 137 8 (0) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_8_1_0
    have q4 : cell 137 8 (0) (-1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_8_1_0
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_9_1_0 : cell 137 9 1 0 = false := by
  with_reducible
    have q0 : cell 137 8 (1) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_8_1_0
    have q1 : cell 137 8 (2) (0) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_8_2_0
    have q2 : cell 137 8 (0) (0) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_8_0_0
    have q3 : cell 137 8 (1) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_8_1_1
    have q4 : cell 137 8 (1) (-1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_8_1_1
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_9_1_1 : cell 137 9 1 1 = true := by
  with_reducible
    have q0 : cell 137 8 (1) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_8_1_1
    have q1 : cell 137 8 (2) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_8_2_1
    have q2 : cell 137 8 (0) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_8_1_0
    have q3 : cell 137 8 (1) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_8_2_1
    have q4 : cell 137 8 (1) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_8_1_0
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_9_2_0 : cell 137 9 2 0 = true := by
  with_reducible
    have q0 : cell 137 8 (2) (0) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_8_2_0
    have q1 : cell 137 8 (3) (0) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_8_3_0
    have q2 : cell 137 8 (1) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_8_1_0
    have q3 : cell 137 8 (2) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_8_2_1
    have q4 : cell 137 8 (2) (-1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_8_2_1
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_9_2_1 : cell 137 9 2 1 = false := by
  with_reducible
    have q0 : cell 137 8 (2) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_8_2_1
    have q1 : cell 137 8 (3) (1) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_8_3_1
    have q2 : cell 137 8 (1) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_8_1_1
    have q3 : cell 137 8 (2) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_8_2_2
    have q4 : cell 137 8 (2) (0) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_8_2_0
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_9_2_2 : cell 137 9 2 2 = true := by
  with_reducible
    have q0 : cell 137 8 (2) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_8_2_2
    have q1 : cell 137 8 (3) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_8_3_2
    have q2 : cell 137 8 (1) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_8_2_1
    have q3 : cell 137 8 (2) (3) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_8_3_2
    have q4 : cell 137 8 (2) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_8_2_1
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_9_3_0 : cell 137 9 3 0 = false := by
  with_reducible
    have q0 : cell 137 8 (3) (0) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_8_3_0
    have q1 : cell 137 8 (4) (0) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_8_4_0
    have q2 : cell 137 8 (2) (0) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_8_2_0
    have q3 : cell 137 8 (3) (1) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_8_3_1
    have q4 : cell 137 8 (3) (-1) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_8_3_1
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_9_3_1 : cell 137 9 3 1 = true := by
  with_reducible
    have q0 : cell 137 8 (3) (1) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_8_3_1
    have q1 : cell 137 8 (4) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_8_4_1
    have q2 : cell 137 8 (2) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_8_2_1
    have q3 : cell 137 8 (3) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_8_3_2
    have q4 : cell 137 8 (3) (0) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_8_3_0
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_9_3_2 : cell 137 9 3 2 = false := by
  with_reducible
    have q0 : cell 137 8 (3) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_8_3_2
    have q1 : cell 137 8 (4) (2) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_8_4_2
    have q2 : cell 137 8 (2) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_8_2_2
    have q3 : cell 137 8 (3) (3) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_8_3_3
    have q4 : cell 137 8 (3) (1) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_8_3_1
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_9_3_3 : cell 137 9 3 3 = true := by
  with_reducible
    have q0 : cell 137 8 (3) (3) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_8_3_3
    have q1 : cell 137 8 (4) (3) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_8_4_3
    have q2 : cell 137 8 (2) (3) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_8_3_2
    have q3 : cell 137 8 (3) (4) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_8_4_3
    have q4 : cell 137 8 (3) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_8_3_2
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_9_4_0 : cell 137 9 4 0 = true := by
  with_reducible
    have q0 : cell 137 8 (4) (0) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_8_4_0
    have q1 : cell 137 8 (5) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_8_5_0
    have q2 : cell 137 8 (3) (0) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_8_3_0
    have q3 : cell 137 8 (4) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_8_4_1
    have q4 : cell 137 8 (4) (-1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_8_4_1
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_9_4_1 : cell 137 9 4 1 = false := by
  with_reducible
    have q0 : cell 137 8 (4) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_8_4_1
    have q1 : cell 137 8 (5) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_8_5_1
    have q2 : cell 137 8 (3) (1) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_8_3_1
    have q3 : cell 137 8 (4) (2) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_8_4_2
    have q4 : cell 137 8 (4) (0) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_8_4_0
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_9_4_2 : cell 137 9 4 2 = false := by
  with_reducible
    have q0 : cell 137 8 (4) (2) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_8_4_2
    have q1 : cell 137 8 (5) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_8_5_2
    have q2 : cell 137 8 (3) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_8_3_2
    have q3 : cell 137 8 (4) (3) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_8_4_3
    have q4 : cell 137 8 (4) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_8_4_1
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_9_4_3 : cell 137 9 4 3 = false := by
  with_reducible
    have q0 : cell 137 8 (4) (3) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_8_4_3
    have q1 : cell 137 8 (5) (3) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_8_5_3
    have q2 : cell 137 8 (3) (3) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_8_3_3
    have q3 : cell 137 8 (4) (4) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_8_4_4
    have q4 : cell 137 8 (4) (2) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_8_4_2
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_9_4_4 : cell 137 9 4 4 = true := by
  with_reducible
    have q0 : cell 137 8 (4) (4) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_8_4_4
    have q1 : cell 137 8 (5) (4) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 8 5 4 (by decide))
    have q2 : cell 137 8 (3) (4) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_8_4_3
    have q3 : cell 137 8 (4) (5) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 8 5 4 (by decide))
    have q4 : cell 137 8 (4) (3) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_8_4_3
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_9_5_0 : cell 137 9 5 0 = false := by
  with_reducible
    have q0 : cell 137 8 (5) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_8_5_0
    have q1 : cell 137 8 (6) (0) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_8_6_0
    have q2 : cell 137 8 (4) (0) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_8_4_0
    have q3 : cell 137 8 (5) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_8_5_1
    have q4 : cell 137 8 (5) (-1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_8_5_1
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_9_5_1 : cell 137 9 5 1 = true := by
  with_reducible
    have q0 : cell 137 8 (5) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_8_5_1
    have q1 : cell 137 8 (6) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_8_6_1
    have q2 : cell 137 8 (4) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_8_4_1
    have q3 : cell 137 8 (5) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_8_5_2
    have q4 : cell 137 8 (5) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_8_5_0
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_9_5_2 : cell 137 9 5 2 = false := by
  with_reducible
    have q0 : cell 137 8 (5) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_8_5_2
    have q1 : cell 137 8 (6) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_8_6_2
    have q2 : cell 137 8 (4) (2) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_8_4_2
    have q3 : cell 137 8 (5) (3) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_8_5_3
    have q4 : cell 137 8 (5) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_8_5_1
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_9_5_3 : cell 137 9 5 3 = true := by
  with_reducible
    have q0 : cell 137 8 (5) (3) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_8_5_3
    have q1 : cell 137 8 (6) (3) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 8 6 3 (by decide))
    have q2 : cell 137 8 (4) (3) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_8_4_3
    have q3 : cell 137 8 (5) (4) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 8 5 4 (by decide))
    have q4 : cell 137 8 (5) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_8_5_2
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_9_5_4 : cell 137 9 5 4 = true := by
  with_reducible
    have q0 : cell 137 8 (5) (4) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 8 5 4 (by decide))
    have q1 : cell 137 8 (6) (4) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 8 6 4 (by decide))
    have q2 : cell 137 8 (4) (4) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_8_4_4
    have q3 : cell 137 8 (5) (5) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 8 5 5 (by decide))
    have q4 : cell 137 8 (5) (3) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_8_5_3
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_9_6_0 : cell 137 9 6 0 = false := by
  with_reducible
    have q0 : cell 137 8 (6) (0) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_8_6_0
    have q1 : cell 137 8 (7) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_8_7_0
    have q2 : cell 137 8 (5) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_8_5_0
    have q3 : cell 137 8 (6) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_8_6_1
    have q4 : cell 137 8 (6) (-1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_8_6_1
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_9_6_1 : cell 137 9 6 1 = false := by
  with_reducible
    have q0 : cell 137 8 (6) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_8_6_1
    have q1 : cell 137 8 (7) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_8_7_1
    have q2 : cell 137 8 (5) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_8_5_1
    have q3 : cell 137 8 (6) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_8_6_2
    have q4 : cell 137 8 (6) (0) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_8_6_0
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_9_6_2 : cell 137 9 6 2 = true := by
  with_reducible
    have q0 : cell 137 8 (6) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_8_6_2
    have q1 : cell 137 8 (7) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 8 7 2 (by decide))
    have q2 : cell 137 8 (5) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_8_5_2
    have q3 : cell 137 8 (6) (3) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 8 6 3 (by decide))
    have q4 : cell 137 8 (6) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_8_6_1
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_9_6_3 : cell 137 9 6 3 = true := by
  with_reducible
    have q0 : cell 137 8 (6) (3) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 8 6 3 (by decide))
    have q1 : cell 137 8 (7) (3) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 8 7 3 (by decide))
    have q2 : cell 137 8 (5) (3) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_8_5_3
    have q3 : cell 137 8 (6) (4) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 8 6 4 (by decide))
    have q4 : cell 137 8 (6) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_8_6_2
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_9_7_0 : cell 137 9 7 0 = false := by
  with_reducible
    have q0 : cell 137 8 (7) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_8_7_0
    have q1 : cell 137 8 (8) (0) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_8_8_0
    have q2 : cell 137 8 (6) (0) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_8_6_0
    have q3 : cell 137 8 (7) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_8_7_1
    have q4 : cell 137 8 (7) (-1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_8_7_1
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_9_7_1 : cell 137 9 7 1 = true := by
  with_reducible
    have q0 : cell 137 8 (7) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_8_7_1
    have q1 : cell 137 8 (8) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 8 8 1 (by decide))
    have q2 : cell 137 8 (6) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_8_6_1
    have q3 : cell 137 8 (7) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 8 7 2 (by decide))
    have q4 : cell 137 8 (7) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_8_7_0
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_9_7_2 : cell 137 9 7 2 = true := by
  with_reducible
    have q0 : cell 137 8 (7) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 8 7 2 (by decide))
    have q1 : cell 137 8 (8) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 8 8 2 (by decide))
    have q2 : cell 137 8 (6) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_8_6_2
    have q3 : cell 137 8 (7) (3) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 8 7 3 (by decide))
    have q4 : cell 137 8 (7) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_8_7_1
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_9_8_0 : cell 137 9 8 0 = false := by
  with_reducible
    have q0 : cell 137 8 (8) (0) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_8_8_0
    have q1 : cell 137 8 (9) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 8 9 0 (by decide))
    have q2 : cell 137 8 (7) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_8_7_0
    have q3 : cell 137 8 (8) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 8 8 1 (by decide))
    have q4 : cell 137 8 (8) (-1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 8 8 1 (by decide))
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_9_8_1 : cell 137 9 8 1 = false := by
  with_reducible
    have q0 : cell 137 8 (8) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 8 8 1 (by decide))
    have q1 : cell 137 8 (9) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 8 9 1 (by decide))
    have q2 : cell 137 8 (7) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_8_7_1
    have q3 : cell 137 8 (8) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 8 8 2 (by decide))
    have q4 : cell 137 8 (8) (0) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_8_8_0
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_9_9_0 : cell 137 9 9 0 = false := by
  with_reducible
    have q0 : cell 137 8 (9) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 8 9 0 (by decide))
    have q1 : cell 137 8 (10) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 8 10 0 (by decide))
    have q2 : cell 137 8 (8) (0) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_8_8_0
    have q3 : cell 137 8 (9) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 8 9 1 (by decide))
    have q4 : cell 137 8 (9) (-1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 8 9 1 (by decide))
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_10_0_0 : cell 137 10 0 0 = true := by
  with_reducible
    have q0 : cell 137 9 (0) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_9_0_0
    have q1 : cell 137 9 (1) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_9_1_0
    have q2 : cell 137 9 (-1) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_9_1_0
    have q3 : cell 137 9 (0) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_9_1_0
    have q4 : cell 137 9 (0) (-1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_9_1_0
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_10_1_0 : cell 137 10 1 0 = false := by
  with_reducible
    have q0 : cell 137 9 (1) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_9_1_0
    have q1 : cell 137 9 (2) (0) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_9_2_0
    have q2 : cell 137 9 (0) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_9_0_0
    have q3 : cell 137 9 (1) (1) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_9_1_1
    have q4 : cell 137 9 (1) (-1) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_9_1_1
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_10_1_1 : cell 137 10 1 1 = false := by
  with_reducible
    have q0 : cell 137 9 (1) (1) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_9_1_1
    have q1 : cell 137 9 (2) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_9_2_1
    have q2 : cell 137 9 (0) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_9_1_0
    have q3 : cell 137 9 (1) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_9_2_1
    have q4 : cell 137 9 (1) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_9_1_0
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_10_2_0 : cell 137 10 2 0 = false := by
  with_reducible
    have q0 : cell 137 9 (2) (0) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_9_2_0
    have q1 : cell 137 9 (3) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_9_3_0
    have q2 : cell 137 9 (1) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_9_1_0
    have q3 : cell 137 9 (2) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_9_2_1
    have q4 : cell 137 9 (2) (-1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_9_2_1
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_10_2_1 : cell 137 10 2 1 = false := by
  with_reducible
    have q0 : cell 137 9 (2) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_9_2_1
    have q1 : cell 137 9 (3) (1) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_9_3_1
    have q2 : cell 137 9 (1) (1) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_9_1_1
    have q3 : cell 137 9 (2) (2) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_9_2_2
    have q4 : cell 137 9 (2) (0) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_9_2_0
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_10_2_2 : cell 137 10 2 2 = false := by
  with_reducible
    have q0 : cell 137 9 (2) (2) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_9_2_2
    have q1 : cell 137 9 (3) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_9_3_2
    have q2 : cell 137 9 (1) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_9_2_1
    have q3 : cell 137 9 (2) (3) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_9_3_2
    have q4 : cell 137 9 (2) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_9_2_1
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_10_3_0 : cell 137 10 3 0 = false := by
  with_reducible
    have q0 : cell 137 9 (3) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_9_3_0
    have q1 : cell 137 9 (4) (0) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_9_4_0
    have q2 : cell 137 9 (2) (0) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_9_2_0
    have q3 : cell 137 9 (3) (1) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_9_3_1
    have q4 : cell 137 9 (3) (-1) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_9_3_1
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_10_3_1 : cell 137 10 3 1 = false := by
  with_reducible
    have q0 : cell 137 9 (3) (1) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_9_3_1
    have q1 : cell 137 9 (4) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_9_4_1
    have q2 : cell 137 9 (2) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_9_2_1
    have q3 : cell 137 9 (3) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_9_3_2
    have q4 : cell 137 9 (3) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_9_3_0
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_10_3_2 : cell 137 10 3 2 = false := by
  with_reducible
    have q0 : cell 137 9 (3) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_9_3_2
    have q1 : cell 137 9 (4) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_9_4_2
    have q2 : cell 137 9 (2) (2) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_9_2_2
    have q3 : cell 137 9 (3) (3) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_9_3_3
    have q4 : cell 137 9 (3) (1) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_9_3_1
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_10_3_3 : cell 137 10 3 3 = false := by
  with_reducible
    have q0 : cell 137 9 (3) (3) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_9_3_3
    have q1 : cell 137 9 (4) (3) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_9_4_3
    have q2 : cell 137 9 (2) (3) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_9_3_2
    have q3 : cell 137 9 (3) (4) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_9_4_3
    have q4 : cell 137 9 (3) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_9_3_2
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_10_4_0 : cell 137 10 4 0 = false := by
  with_reducible
    have q0 : cell 137 9 (4) (0) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_9_4_0
    have q1 : cell 137 9 (5) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_9_5_0
    have q2 : cell 137 9 (3) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_9_3_0
    have q3 : cell 137 9 (4) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_9_4_1
    have q4 : cell 137 9 (4) (-1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_9_4_1
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_10_4_1 : cell 137 10 4 1 = false := by
  with_reducible
    have q0 : cell 137 9 (4) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_9_4_1
    have q1 : cell 137 9 (5) (1) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_9_5_1
    have q2 : cell 137 9 (3) (1) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_9_3_1
    have q3 : cell 137 9 (4) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_9_4_2
    have q4 : cell 137 9 (4) (0) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_9_4_0
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_10_4_2 : cell 137 10 4 2 = true := by
  with_reducible
    have q0 : cell 137 9 (4) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_9_4_2
    have q1 : cell 137 9 (5) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_9_5_2
    have q2 : cell 137 9 (3) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_9_3_2
    have q3 : cell 137 9 (4) (3) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_9_4_3
    have q4 : cell 137 9 (4) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_9_4_1
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_10_4_3 : cell 137 10 4 3 = false := by
  with_reducible
    have q0 : cell 137 9 (4) (3) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_9_4_3
    have q1 : cell 137 9 (5) (3) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_9_5_3
    have q2 : cell 137 9 (3) (3) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_9_3_3
    have q3 : cell 137 9 (4) (4) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_9_4_4
    have q4 : cell 137 9 (4) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_9_4_2
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_10_4_4 : cell 137 10 4 4 = false := by
  with_reducible
    have q0 : cell 137 9 (4) (4) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_9_4_4
    have q1 : cell 137 9 (5) (4) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_9_5_4
    have q2 : cell 137 9 (3) (4) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_9_4_3
    have q3 : cell 137 9 (4) (5) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_9_5_4
    have q4 : cell 137 9 (4) (3) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_9_4_3
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_10_5_0 : cell 137 10 5 0 = false := by
  with_reducible
    have q0 : cell 137 9 (5) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_9_5_0
    have q1 : cell 137 9 (6) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_9_6_0
    have q2 : cell 137 9 (4) (0) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_9_4_0
    have q3 : cell 137 9 (5) (1) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_9_5_1
    have q4 : cell 137 9 (5) (-1) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_9_5_1
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_10_5_1 : cell 137 10 5 1 = false := by
  with_reducible
    have q0 : cell 137 9 (5) (1) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_9_5_1
    have q1 : cell 137 9 (6) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_9_6_1
    have q2 : cell 137 9 (4) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_9_4_1
    have q3 : cell 137 9 (5) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_9_5_2
    have q4 : cell 137 9 (5) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_9_5_0
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_10_5_2 : cell 137 10 5 2 = false := by
  with_reducible
    have q0 : cell 137 9 (5) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_9_5_2
    have q1 : cell 137 9 (6) (2) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_9_6_2
    have q2 : cell 137 9 (4) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_9_4_2
    have q3 : cell 137 9 (5) (3) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_9_5_3
    have q4 : cell 137 9 (5) (1) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_9_5_1
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_10_5_3 : cell 137 10 5 3 = false := by
  with_reducible
    have q0 : cell 137 9 (5) (3) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_9_5_3
    have q1 : cell 137 9 (6) (3) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_9_6_3
    have q2 : cell 137 9 (4) (3) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_9_4_3
    have q3 : cell 137 9 (5) (4) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_9_5_4
    have q4 : cell 137 9 (5) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_9_5_2
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_10_5_4 : cell 137 10 5 4 = false := by
  with_reducible
    have q0 : cell 137 9 (5) (4) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_9_5_4
    have q1 : cell 137 9 (6) (4) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 9 6 4 (by decide))
    have q2 : cell 137 9 (4) (4) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_9_4_4
    have q3 : cell 137 9 (5) (5) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 9 5 5 (by decide))
    have q4 : cell 137 9 (5) (3) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_9_5_3
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_10_5_5 : cell 137 10 5 5 = false := by
  with_reducible
    have q0 : cell 137 9 (5) (5) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 9 5 5 (by decide))
    have q1 : cell 137 9 (6) (5) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 9 6 5 (by decide))
    have q2 : cell 137 9 (4) (5) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_9_5_4
    have q3 : cell 137 9 (5) (6) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 9 6 5 (by decide))
    have q4 : cell 137 9 (5) (4) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_9_5_4
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_10_6_0 : cell 137 10 6 0 = true := by
  with_reducible
    have q0 : cell 137 9 (6) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_9_6_0
    have q1 : cell 137 9 (7) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_9_7_0
    have q2 : cell 137 9 (5) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_9_5_0
    have q3 : cell 137 9 (6) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_9_6_1
    have q4 : cell 137 9 (6) (-1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_9_6_1
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_10_6_1 : cell 137 10 6 1 = false := by
  with_reducible
    have q0 : cell 137 9 (6) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_9_6_1
    have q1 : cell 137 9 (7) (1) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_9_7_1
    have q2 : cell 137 9 (5) (1) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_9_5_1
    have q3 : cell 137 9 (6) (2) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_9_6_2
    have q4 : cell 137 9 (6) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_9_6_0
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_10_6_2 : cell 137 10 6 2 = false := by
  with_reducible
    have q0 : cell 137 9 (6) (2) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_9_6_2
    have q1 : cell 137 9 (7) (2) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_9_7_2
    have q2 : cell 137 9 (5) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_9_5_2
    have q3 : cell 137 9 (6) (3) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_9_6_3
    have q4 : cell 137 9 (6) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_9_6_1
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_10_6_3 : cell 137 10 6 3 = false := by
  with_reducible
    have q0 : cell 137 9 (6) (3) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_9_6_3
    have q1 : cell 137 9 (7) (3) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 9 7 3 (by decide))
    have q2 : cell 137 9 (5) (3) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_9_5_3
    have q3 : cell 137 9 (6) (4) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 9 6 4 (by decide))
    have q4 : cell 137 9 (6) (2) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_9_6_2
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_10_6_4 : cell 137 10 6 4 = false := by
  with_reducible
    have q0 : cell 137 9 (6) (4) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 9 6 4 (by decide))
    have q1 : cell 137 9 (7) (4) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 9 7 4 (by decide))
    have q2 : cell 137 9 (5) (4) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_9_5_4
    have q3 : cell 137 9 (6) (5) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 9 6 5 (by decide))
    have q4 : cell 137 9 (6) (3) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_9_6_3
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_10_7_0 : cell 137 10 7 0 = false := by
  with_reducible
    have q0 : cell 137 9 (7) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_9_7_0
    have q1 : cell 137 9 (8) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_9_8_0
    have q2 : cell 137 9 (6) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_9_6_0
    have q3 : cell 137 9 (7) (1) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_9_7_1
    have q4 : cell 137 9 (7) (-1) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_9_7_1
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_10_7_1 : cell 137 10 7 1 = true := by
  with_reducible
    have q0 : cell 137 9 (7) (1) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_9_7_1
    have q1 : cell 137 9 (8) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_9_8_1
    have q2 : cell 137 9 (6) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_9_6_1
    have q3 : cell 137 9 (7) (2) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_9_7_2
    have q4 : cell 137 9 (7) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_9_7_0
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_10_7_2 : cell 137 10 7 2 = false := by
  with_reducible
    have q0 : cell 137 9 (7) (2) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_9_7_2
    have q1 : cell 137 9 (8) (2) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 9 8 2 (by decide))
    have q2 : cell 137 9 (6) (2) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_9_6_2
    have q3 : cell 137 9 (7) (3) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 9 7 3 (by decide))
    have q4 : cell 137 9 (7) (1) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_9_7_1
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_10_7_3 : cell 137 10 7 3 = false := by
  with_reducible
    have q0 : cell 137 9 (7) (3) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 9 7 3 (by decide))
    have q1 : cell 137 9 (8) (3) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 9 8 3 (by decide))
    have q2 : cell 137 9 (6) (3) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_9_6_3
    have q3 : cell 137 9 (7) (4) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 9 7 4 (by decide))
    have q4 : cell 137 9 (7) (2) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_9_7_2
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_10_8_0 : cell 137 10 8 0 = true := by
  with_reducible
    have q0 : cell 137 9 (8) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_9_8_0
    have q1 : cell 137 9 (9) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_9_9_0
    have q2 : cell 137 9 (7) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_9_7_0
    have q3 : cell 137 9 (8) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_9_8_1
    have q4 : cell 137 9 (8) (-1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_9_8_1
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_10_8_1 : cell 137 10 8 1 = false := by
  with_reducible
    have q0 : cell 137 9 (8) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_9_8_1
    have q1 : cell 137 9 (9) (1) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 9 9 1 (by decide))
    have q2 : cell 137 9 (7) (1) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_9_7_1
    have q3 : cell 137 9 (8) (2) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 9 8 2 (by decide))
    have q4 : cell 137 9 (8) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_9_8_0
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_10_8_2 : cell 137 10 8 2 = true := by
  with_reducible
    have q0 : cell 137 9 (8) (2) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 9 8 2 (by decide))
    have q1 : cell 137 9 (9) (2) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 9 9 2 (by decide))
    have q2 : cell 137 9 (7) (2) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_9_7_2
    have q3 : cell 137 9 (8) (3) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 9 8 3 (by decide))
    have q4 : cell 137 9 (8) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_9_8_1
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_10_9_0 : cell 137 10 9 0 = false := by
  with_reducible
    have q0 : cell 137 9 (9) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_9_9_0
    have q1 : cell 137 9 (10) (0) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 9 10 0 (by decide))
    have q2 : cell 137 9 (8) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_9_8_0
    have q3 : cell 137 9 (9) (1) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 9 9 1 (by decide))
    have q4 : cell 137 9 (9) (-1) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 9 9 1 (by decide))
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_10_9_1 : cell 137 10 9 1 = false := by
  with_reducible
    have q0 : cell 137 9 (9) (1) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 9 9 1 (by decide))
    have q1 : cell 137 9 (10) (1) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 9 10 1 (by decide))
    have q2 : cell 137 9 (8) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_9_8_1
    have q3 : cell 137 9 (9) (2) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 9 9 2 (by decide))
    have q4 : cell 137 9 (9) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_9_9_0
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_10_10_0 : cell 137 10 10 0 = true := by
  with_reducible
    have q0 : cell 137 9 (10) (0) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 9 10 0 (by decide))
    have q1 : cell 137 9 (11) (0) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 9 11 0 (by decide))
    have q2 : cell 137 9 (9) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_9_9_0
    have q3 : cell 137 9 (10) (1) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 9 10 1 (by decide))
    have q4 : cell 137 9 (10) (-1) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 9 10 1 (by decide))
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_11_0_0 : cell 137 11 0 0 = false := by
  with_reducible
    have q0 : cell 137 10 (0) (0) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_10_0_0
    have q1 : cell 137 10 (1) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_10_1_0
    have q2 : cell 137 10 (-1) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_10_1_0
    have q3 : cell 137 10 (0) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_10_1_0
    have q4 : cell 137 10 (0) (-1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_10_1_0
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_11_1_0 : cell 137 11 1 0 = false := by
  with_reducible
    have q0 : cell 137 10 (1) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_10_1_0
    have q1 : cell 137 10 (2) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_10_2_0
    have q2 : cell 137 10 (0) (0) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_10_0_0
    have q3 : cell 137 10 (1) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_10_1_1
    have q4 : cell 137 10 (1) (-1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_10_1_1
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_11_1_1 : cell 137 11 1 1 = true := by
  with_reducible
    have q0 : cell 137 10 (1) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_10_1_1
    have q1 : cell 137 10 (2) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_10_2_1
    have q2 : cell 137 10 (0) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_10_1_0
    have q3 : cell 137 10 (1) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_10_2_1
    have q4 : cell 137 10 (1) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_10_1_0
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_11_2_0 : cell 137 11 2 0 = true := by
  with_reducible
    have q0 : cell 137 10 (2) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_10_2_0
    have q1 : cell 137 10 (3) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_10_3_0
    have q2 : cell 137 10 (1) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_10_1_0
    have q3 : cell 137 10 (2) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_10_2_1
    have q4 : cell 137 10 (2) (-1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_10_2_1
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_11_2_1 : cell 137 11 2 1 = true := by
  with_reducible
    have q0 : cell 137 10 (2) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_10_2_1
    have q1 : cell 137 10 (3) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_10_3_1
    have q2 : cell 137 10 (1) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_10_1_1
    have q3 : cell 137 10 (2) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_10_2_2
    have q4 : cell 137 10 (2) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_10_2_0
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_11_2_2 : cell 137 11 2 2 = true := by
  with_reducible
    have q0 : cell 137 10 (2) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_10_2_2
    have q1 : cell 137 10 (3) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_10_3_2
    have q2 : cell 137 10 (1) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_10_2_1
    have q3 : cell 137 10 (2) (3) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_10_3_2
    have q4 : cell 137 10 (2) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_10_2_1
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_11_3_0 : cell 137 11 3 0 = true := by
  with_reducible
    have q0 : cell 137 10 (3) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_10_3_0
    have q1 : cell 137 10 (4) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_10_4_0
    have q2 : cell 137 10 (2) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_10_2_0
    have q3 : cell 137 10 (3) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_10_3_1
    have q4 : cell 137 10 (3) (-1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_10_3_1
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_11_3_1 : cell 137 11 3 1 = true := by
  with_reducible
    have q0 : cell 137 10 (3) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_10_3_1
    have q1 : cell 137 10 (4) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_10_4_1
    have q2 : cell 137 10 (2) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_10_2_1
    have q3 : cell 137 10 (3) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_10_3_2
    have q4 : cell 137 10 (3) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_10_3_0
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_11_3_2 : cell 137 11 3 2 = false := by
  with_reducible
    have q0 : cell 137 10 (3) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_10_3_2
    have q1 : cell 137 10 (4) (2) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_10_4_2
    have q2 : cell 137 10 (2) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_10_2_2
    have q3 : cell 137 10 (3) (3) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_10_3_3
    have q4 : cell 137 10 (3) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_10_3_1
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_11_3_3 : cell 137 11 3 3 = true := by
  with_reducible
    have q0 : cell 137 10 (3) (3) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_10_3_3
    have q1 : cell 137 10 (4) (3) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_10_4_3
    have q2 : cell 137 10 (2) (3) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_10_3_2
    have q3 : cell 137 10 (3) (4) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_10_4_3
    have q4 : cell 137 10 (3) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_10_3_2
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_11_4_0 : cell 137 11 4 0 = true := by
  with_reducible
    have q0 : cell 137 10 (4) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_10_4_0
    have q1 : cell 137 10 (5) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_10_5_0
    have q2 : cell 137 10 (3) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_10_3_0
    have q3 : cell 137 10 (4) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_10_4_1
    have q4 : cell 137 10 (4) (-1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_10_4_1
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_11_4_1 : cell 137 11 4 1 = false := by
  with_reducible
    have q0 : cell 137 10 (4) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_10_4_1
    have q1 : cell 137 10 (5) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_10_5_1
    have q2 : cell 137 10 (3) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_10_3_1
    have q3 : cell 137 10 (4) (2) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_10_4_2
    have q4 : cell 137 10 (4) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_10_4_0
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_11_4_2 : cell 137 11 4 2 = false := by
  with_reducible
    have q0 : cell 137 10 (4) (2) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_10_4_2
    have q1 : cell 137 10 (5) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_10_5_2
    have q2 : cell 137 10 (3) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_10_3_2
    have q3 : cell 137 10 (4) (3) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_10_4_3
    have q4 : cell 137 10 (4) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_10_4_1
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_11_4_3 : cell 137 11 4 3 = false := by
  with_reducible
    have q0 : cell 137 10 (4) (3) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_10_4_3
    have q1 : cell 137 10 (5) (3) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_10_5_3
    have q2 : cell 137 10 (3) (3) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_10_3_3
    have q3 : cell 137 10 (4) (4) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_10_4_4
    have q4 : cell 137 10 (4) (2) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_10_4_2
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_11_4_4 : cell 137 11 4 4 = true := by
  with_reducible
    have q0 : cell 137 10 (4) (4) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_10_4_4
    have q1 : cell 137 10 (5) (4) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_10_5_4
    have q2 : cell 137 10 (3) (4) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_10_4_3
    have q3 : cell 137 10 (4) (5) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_10_5_4
    have q4 : cell 137 10 (4) (3) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_10_4_3
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_11_5_0 : cell 137 11 5 0 = false := by
  with_reducible
    have q0 : cell 137 10 (5) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_10_5_0
    have q1 : cell 137 10 (6) (0) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_10_6_0
    have q2 : cell 137 10 (4) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_10_4_0
    have q3 : cell 137 10 (5) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_10_5_1
    have q4 : cell 137 10 (5) (-1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_10_5_1
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_11_5_1 : cell 137 11 5 1 = true := by
  with_reducible
    have q0 : cell 137 10 (5) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_10_5_1
    have q1 : cell 137 10 (6) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_10_6_1
    have q2 : cell 137 10 (4) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_10_4_1
    have q3 : cell 137 10 (5) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_10_5_2
    have q4 : cell 137 10 (5) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_10_5_0
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_11_5_2 : cell 137 11 5 2 = false := by
  with_reducible
    have q0 : cell 137 10 (5) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_10_5_2
    have q1 : cell 137 10 (6) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_10_6_2
    have q2 : cell 137 10 (4) (2) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_10_4_2
    have q3 : cell 137 10 (5) (3) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_10_5_3
    have q4 : cell 137 10 (5) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_10_5_1
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_11_5_3 : cell 137 11 5 3 = true := by
  with_reducible
    have q0 : cell 137 10 (5) (3) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_10_5_3
    have q1 : cell 137 10 (6) (3) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_10_6_3
    have q2 : cell 137 10 (4) (3) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_10_4_3
    have q3 : cell 137 10 (5) (4) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_10_5_4
    have q4 : cell 137 10 (5) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_10_5_2
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_11_5_4 : cell 137 11 5 4 = true := by
  with_reducible
    have q0 : cell 137 10 (5) (4) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_10_5_4
    have q1 : cell 137 10 (6) (4) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_10_6_4
    have q2 : cell 137 10 (4) (4) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_10_4_4
    have q3 : cell 137 10 (5) (5) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_10_5_5
    have q4 : cell 137 10 (5) (3) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_10_5_3
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_11_5_5 : cell 137 11 5 5 = true := by
  with_reducible
    have q0 : cell 137 10 (5) (5) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_10_5_5
    have q1 : cell 137 10 (6) (5) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 10 6 5 (by decide))
    have q2 : cell 137 10 (4) (5) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_10_5_4
    have q3 : cell 137 10 (5) (6) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 10 6 5 (by decide))
    have q4 : cell 137 10 (5) (4) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_10_5_4
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_11_6_0 : cell 137 11 6 0 = false := by
  with_reducible
    have q0 : cell 137 10 (6) (0) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_10_6_0
    have q1 : cell 137 10 (7) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_10_7_0
    have q2 : cell 137 10 (5) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_10_5_0
    have q3 : cell 137 10 (6) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_10_6_1
    have q4 : cell 137 10 (6) (-1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_10_6_1
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_11_6_1 : cell 137 11 6 1 = false := by
  with_reducible
    have q0 : cell 137 10 (6) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_10_6_1
    have q1 : cell 137 10 (7) (1) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_10_7_1
    have q2 : cell 137 10 (5) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_10_5_1
    have q3 : cell 137 10 (6) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_10_6_2
    have q4 : cell 137 10 (6) (0) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_10_6_0
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_11_6_2 : cell 137 11 6 2 = true := by
  with_reducible
    have q0 : cell 137 10 (6) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_10_6_2
    have q1 : cell 137 10 (7) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_10_7_2
    have q2 : cell 137 10 (5) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_10_5_2
    have q3 : cell 137 10 (6) (3) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_10_6_3
    have q4 : cell 137 10 (6) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_10_6_1
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_11_6_3 : cell 137 11 6 3 = true := by
  with_reducible
    have q0 : cell 137 10 (6) (3) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_10_6_3
    have q1 : cell 137 10 (7) (3) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_10_7_3
    have q2 : cell 137 10 (5) (3) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_10_5_3
    have q3 : cell 137 10 (6) (4) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_10_6_4
    have q4 : cell 137 10 (6) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_10_6_2
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_11_6_4 : cell 137 11 6 4 = true := by
  with_reducible
    have q0 : cell 137 10 (6) (4) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_10_6_4
    have q1 : cell 137 10 (7) (4) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 10 7 4 (by decide))
    have q2 : cell 137 10 (5) (4) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_10_5_4
    have q3 : cell 137 10 (6) (5) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 10 6 5 (by decide))
    have q4 : cell 137 10 (6) (3) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_10_6_3
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_11_6_5 : cell 137 11 6 5 = true := by
  with_reducible
    have q0 : cell 137 10 (6) (5) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 10 6 5 (by decide))
    have q1 : cell 137 10 (7) (5) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 10 7 5 (by decide))
    have q2 : cell 137 10 (5) (5) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_10_5_5
    have q3 : cell 137 10 (6) (6) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 10 6 6 (by decide))
    have q4 : cell 137 10 (6) (4) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_10_6_4
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_11_7_0 : cell 137 11 7 0 = false := by
  with_reducible
    have q0 : cell 137 10 (7) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_10_7_0
    have q1 : cell 137 10 (8) (0) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_10_8_0
    have q2 : cell 137 10 (6) (0) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_10_6_0
    have q3 : cell 137 10 (7) (1) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_10_7_1
    have q4 : cell 137 10 (7) (-1) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_10_7_1
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_11_7_1 : cell 137 11 7 1 = false := by
  with_reducible
    have q0 : cell 137 10 (7) (1) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_10_7_1
    have q1 : cell 137 10 (8) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_10_8_1
    have q2 : cell 137 10 (6) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_10_6_1
    have q3 : cell 137 10 (7) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_10_7_2
    have q4 : cell 137 10 (7) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_10_7_0
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_11_7_2 : cell 137 11 7 2 = false := by
  with_reducible
    have q0 : cell 137 10 (7) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_10_7_2
    have q1 : cell 137 10 (8) (2) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_10_8_2
    have q2 : cell 137 10 (6) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_10_6_2
    have q3 : cell 137 10 (7) (3) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_10_7_3
    have q4 : cell 137 10 (7) (1) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_10_7_1
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_11_7_3 : cell 137 11 7 3 = true := by
  with_reducible
    have q0 : cell 137 10 (7) (3) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_10_7_3
    have q1 : cell 137 10 (8) (3) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 10 8 3 (by decide))
    have q2 : cell 137 10 (6) (3) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_10_6_3
    have q3 : cell 137 10 (7) (4) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 10 7 4 (by decide))
    have q4 : cell 137 10 (7) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_10_7_2
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_11_7_4 : cell 137 11 7 4 = true := by
  with_reducible
    have q0 : cell 137 10 (7) (4) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 10 7 4 (by decide))
    have q1 : cell 137 10 (8) (4) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 10 8 4 (by decide))
    have q2 : cell 137 10 (6) (4) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_10_6_4
    have q3 : cell 137 10 (7) (5) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 10 7 5 (by decide))
    have q4 : cell 137 10 (7) (3) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_10_7_3
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_11_8_0 : cell 137 11 8 0 = false := by
  with_reducible
    have q0 : cell 137 10 (8) (0) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_10_8_0
    have q1 : cell 137 10 (9) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_10_9_0
    have q2 : cell 137 10 (7) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_10_7_0
    have q3 : cell 137 10 (8) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_10_8_1
    have q4 : cell 137 10 (8) (-1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_10_8_1
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_11_8_1 : cell 137 11 8 1 = false := by
  with_reducible
    have q0 : cell 137 10 (8) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_10_8_1
    have q1 : cell 137 10 (9) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_10_9_1
    have q2 : cell 137 10 (7) (1) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_10_7_1
    have q3 : cell 137 10 (8) (2) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_10_8_2
    have q4 : cell 137 10 (8) (0) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_10_8_0
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_11_8_2 : cell 137 11 8 2 = false := by
  with_reducible
    have q0 : cell 137 10 (8) (2) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_10_8_2
    have q1 : cell 137 10 (9) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 10 9 2 (by decide))
    have q2 : cell 137 10 (7) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_10_7_2
    have q3 : cell 137 10 (8) (3) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 10 8 3 (by decide))
    have q4 : cell 137 10 (8) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_10_8_1
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_11_8_3 : cell 137 11 8 3 = false := by
  with_reducible
    have q0 : cell 137 10 (8) (3) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 10 8 3 (by decide))
    have q1 : cell 137 10 (9) (3) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 10 9 3 (by decide))
    have q2 : cell 137 10 (7) (3) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_10_7_3
    have q3 : cell 137 10 (8) (4) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 10 8 4 (by decide))
    have q4 : cell 137 10 (8) (2) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_10_8_2
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_11_9_0 : cell 137 11 9 0 = false := by
  with_reducible
    have q0 : cell 137 10 (9) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_10_9_0
    have q1 : cell 137 10 (10) (0) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_10_10_0
    have q2 : cell 137 10 (8) (0) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_10_8_0
    have q3 : cell 137 10 (9) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_10_9_1
    have q4 : cell 137 10 (9) (-1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_10_9_1
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_11_9_1 : cell 137 11 9 1 = true := by
  with_reducible
    have q0 : cell 137 10 (9) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_10_9_1
    have q1 : cell 137 10 (10) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 10 10 1 (by decide))
    have q2 : cell 137 10 (8) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_10_8_1
    have q3 : cell 137 10 (9) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 10 9 2 (by decide))
    have q4 : cell 137 10 (9) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_10_9_0
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_11_9_2 : cell 137 11 9 2 = false := by
  with_reducible
    have q0 : cell 137 10 (9) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 10 9 2 (by decide))
    have q1 : cell 137 10 (10) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 10 10 2 (by decide))
    have q2 : cell 137 10 (8) (2) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_10_8_2
    have q3 : cell 137 10 (9) (3) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 10 9 3 (by decide))
    have q4 : cell 137 10 (9) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_10_9_1
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_11_10_0 : cell 137 11 10 0 = false := by
  with_reducible
    have q0 : cell 137 10 (10) (0) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_10_10_0
    have q1 : cell 137 10 (11) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 10 11 0 (by decide))
    have q2 : cell 137 10 (9) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_10_9_0
    have q3 : cell 137 10 (10) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 10 10 1 (by decide))
    have q4 : cell 137 10 (10) (-1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 10 10 1 (by decide))
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_11_10_1 : cell 137 11 10 1 = false := by
  with_reducible
    have q0 : cell 137 10 (10) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 10 10 1 (by decide))
    have q1 : cell 137 10 (11) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 10 11 1 (by decide))
    have q2 : cell 137 10 (9) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_10_9_1
    have q3 : cell 137 10 (10) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 10 10 2 (by decide))
    have q4 : cell 137 10 (10) (0) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_10_10_0
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_11_11_0 : cell 137 11 11 0 = false := by
  with_reducible
    have q0 : cell 137 10 (11) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 10 11 0 (by decide))
    have q1 : cell 137 10 (12) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 10 12 0 (by decide))
    have q2 : cell 137 10 (10) (0) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_10_10_0
    have q3 : cell 137 10 (11) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 10 11 1 (by decide))
    have q4 : cell 137 10 (11) (-1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 10 11 1 (by decide))
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_12_0_0 : cell 137 12 0 0 = true := by
  with_reducible
    have q0 : cell 137 11 (0) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_11_0_0
    have q1 : cell 137 11 (1) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_11_1_0
    have q2 : cell 137 11 (-1) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_11_1_0
    have q3 : cell 137 11 (0) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_11_1_0
    have q4 : cell 137 11 (0) (-1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_11_1_0
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_12_1_0 : cell 137 12 1 0 = false := by
  with_reducible
    have q0 : cell 137 11 (1) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_11_1_0
    have q1 : cell 137 11 (2) (0) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_11_2_0
    have q2 : cell 137 11 (0) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_11_0_0
    have q3 : cell 137 11 (1) (1) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_11_1_1
    have q4 : cell 137 11 (1) (-1) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_11_1_1
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_12_1_1 : cell 137 12 1 1 = false := by
  with_reducible
    have q0 : cell 137 11 (1) (1) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_11_1_1
    have q1 : cell 137 11 (2) (1) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_11_2_1
    have q2 : cell 137 11 (0) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_11_1_0
    have q3 : cell 137 11 (1) (2) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_11_2_1
    have q4 : cell 137 11 (1) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_11_1_0
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_12_2_0 : cell 137 12 2 0 = true := by
  with_reducible
    have q0 : cell 137 11 (2) (0) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_11_2_0
    have q1 : cell 137 11 (3) (0) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_11_3_0
    have q2 : cell 137 11 (1) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_11_1_0
    have q3 : cell 137 11 (2) (1) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_11_2_1
    have q4 : cell 137 11 (2) (-1) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_11_2_1
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_12_2_1 : cell 137 12 2 1 = false := by
  with_reducible
    have q0 : cell 137 11 (2) (1) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_11_2_1
    have q1 : cell 137 11 (3) (1) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_11_3_1
    have q2 : cell 137 11 (1) (1) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_11_1_1
    have q3 : cell 137 11 (2) (2) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_11_2_2
    have q4 : cell 137 11 (2) (0) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_11_2_0
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_12_2_2 : cell 137 12 2 2 = false := by
  with_reducible
    have q0 : cell 137 11 (2) (2) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_11_2_2
    have q1 : cell 137 11 (3) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_11_3_2
    have q2 : cell 137 11 (1) (2) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_11_2_1
    have q3 : cell 137 11 (2) (3) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_11_3_2
    have q4 : cell 137 11 (2) (1) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_11_2_1
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_12_3_0 : cell 137 12 3 0 = false := by
  with_reducible
    have q0 : cell 137 11 (3) (0) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_11_3_0
    have q1 : cell 137 11 (4) (0) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_11_4_0
    have q2 : cell 137 11 (2) (0) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_11_2_0
    have q3 : cell 137 11 (3) (1) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_11_3_1
    have q4 : cell 137 11 (3) (-1) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_11_3_1
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_12_3_1 : cell 137 12 3 1 = false := by
  with_reducible
    have q0 : cell 137 11 (3) (1) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_11_3_1
    have q1 : cell 137 11 (4) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_11_4_1
    have q2 : cell 137 11 (2) (1) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_11_2_1
    have q3 : cell 137 11 (3) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_11_3_2
    have q4 : cell 137 11 (3) (0) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_11_3_0
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_12_3_2 : cell 137 12 3 2 = false := by
  with_reducible
    have q0 : cell 137 11 (3) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_11_3_2
    have q1 : cell 137 11 (4) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_11_4_2
    have q2 : cell 137 11 (2) (2) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_11_2_2
    have q3 : cell 137 11 (3) (3) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_11_3_3
    have q4 : cell 137 11 (3) (1) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_11_3_1
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_12_3_3 : cell 137 12 3 3 = false := by
  with_reducible
    have q0 : cell 137 11 (3) (3) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_11_3_3
    have q1 : cell 137 11 (4) (3) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_11_4_3
    have q2 : cell 137 11 (2) (3) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_11_3_2
    have q3 : cell 137 11 (3) (4) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_11_4_3
    have q4 : cell 137 11 (3) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_11_3_2
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_12_4_0 : cell 137 12 4 0 = true := by
  with_reducible
    have q0 : cell 137 11 (4) (0) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_11_4_0
    have q1 : cell 137 11 (5) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_11_5_0
    have q2 : cell 137 11 (3) (0) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_11_3_0
    have q3 : cell 137 11 (4) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_11_4_1
    have q4 : cell 137 11 (4) (-1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_11_4_1
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_12_4_1 : cell 137 12 4 1 = false := by
  with_reducible
    have q0 : cell 137 11 (4) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_11_4_1
    have q1 : cell 137 11 (5) (1) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_11_5_1
    have q2 : cell 137 11 (3) (1) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_11_3_1
    have q3 : cell 137 11 (4) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_11_4_2
    have q4 : cell 137 11 (4) (0) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_11_4_0
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_12_4_2 : cell 137 12 4 2 = true := by
  with_reducible
    have q0 : cell 137 11 (4) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_11_4_2
    have q1 : cell 137 11 (5) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_11_5_2
    have q2 : cell 137 11 (3) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_11_3_2
    have q3 : cell 137 11 (4) (3) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_11_4_3
    have q4 : cell 137 11 (4) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_11_4_1
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_12_4_3 : cell 137 12 4 3 = false := by
  with_reducible
    have q0 : cell 137 11 (4) (3) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_11_4_3
    have q1 : cell 137 11 (5) (3) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_11_5_3
    have q2 : cell 137 11 (3) (3) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_11_3_3
    have q3 : cell 137 11 (4) (4) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_11_4_4
    have q4 : cell 137 11 (4) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_11_4_2
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_12_4_4 : cell 137 12 4 4 = false := by
  with_reducible
    have q0 : cell 137 11 (4) (4) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_11_4_4
    have q1 : cell 137 11 (5) (4) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_11_5_4
    have q2 : cell 137 11 (3) (4) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_11_4_3
    have q3 : cell 137 11 (4) (5) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_11_5_4
    have q4 : cell 137 11 (4) (3) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_11_4_3
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_12_5_0 : cell 137 12 5 0 = false := by
  with_reducible
    have q0 : cell 137 11 (5) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_11_5_0
    have q1 : cell 137 11 (6) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_11_6_0
    have q2 : cell 137 11 (4) (0) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_11_4_0
    have q3 : cell 137 11 (5) (1) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_11_5_1
    have q4 : cell 137 11 (5) (-1) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_11_5_1
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_12_5_1 : cell 137 12 5 1 = false := by
  with_reducible
    have q0 : cell 137 11 (5) (1) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_11_5_1
    have q1 : cell 137 11 (6) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_11_6_1
    have q2 : cell 137 11 (4) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_11_4_1
    have q3 : cell 137 11 (5) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_11_5_2
    have q4 : cell 137 11 (5) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_11_5_0
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_12_5_2 : cell 137 12 5 2 = false := by
  with_reducible
    have q0 : cell 137 11 (5) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_11_5_2
    have q1 : cell 137 11 (6) (2) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_11_6_2
    have q2 : cell 137 11 (4) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_11_4_2
    have q3 : cell 137 11 (5) (3) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_11_5_3
    have q4 : cell 137 11 (5) (1) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_11_5_1
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_12_5_3 : cell 137 12 5 3 = false := by
  with_reducible
    have q0 : cell 137 11 (5) (3) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_11_5_3
    have q1 : cell 137 11 (6) (3) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_11_6_3
    have q2 : cell 137 11 (4) (3) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_11_4_3
    have q3 : cell 137 11 (5) (4) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_11_5_4
    have q4 : cell 137 11 (5) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_11_5_2
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_12_5_4 : cell 137 12 5 4 = false := by
  with_reducible
    have q0 : cell 137 11 (5) (4) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_11_5_4
    have q1 : cell 137 11 (6) (4) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_11_6_4
    have q2 : cell 137 11 (4) (4) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_11_4_4
    have q3 : cell 137 11 (5) (5) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_11_5_5
    have q4 : cell 137 11 (5) (3) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_11_5_3
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_12_5_5 : cell 137 12 5 5 = false := by
  with_reducible
    have q0 : cell 137 11 (5) (5) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_11_5_5
    have q1 : cell 137 11 (6) (5) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_11_6_5
    have q2 : cell 137 11 (4) (5) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_11_5_4
    have q3 : cell 137 11 (5) (6) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_11_6_5
    have q4 : cell 137 11 (5) (4) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_11_5_4
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_12_6_0 : cell 137 12 6 0 = true := by
  with_reducible
    have q0 : cell 137 11 (6) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_11_6_0
    have q1 : cell 137 11 (7) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_11_7_0
    have q2 : cell 137 11 (5) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_11_5_0
    have q3 : cell 137 11 (6) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_11_6_1
    have q4 : cell 137 11 (6) (-1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_11_6_1
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_12_6_1 : cell 137 12 6 1 = false := by
  with_reducible
    have q0 : cell 137 11 (6) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_11_6_1
    have q1 : cell 137 11 (7) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_11_7_1
    have q2 : cell 137 11 (5) (1) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_11_5_1
    have q3 : cell 137 11 (6) (2) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_11_6_2
    have q4 : cell 137 11 (6) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_11_6_0
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_12_6_2 : cell 137 12 6 2 = true := by
  with_reducible
    have q0 : cell 137 11 (6) (2) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_11_6_2
    have q1 : cell 137 11 (7) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_11_7_2
    have q2 : cell 137 11 (5) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_11_5_2
    have q3 : cell 137 11 (6) (3) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_11_6_3
    have q4 : cell 137 11 (6) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_11_6_1
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_12_6_3 : cell 137 12 6 3 = false := by
  with_reducible
    have q0 : cell 137 11 (6) (3) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_11_6_3
    have q1 : cell 137 11 (7) (3) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_11_7_3
    have q2 : cell 137 11 (5) (3) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_11_5_3
    have q3 : cell 137 11 (6) (4) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_11_6_4
    have q4 : cell 137 11 (6) (2) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_11_6_2
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_12_6_4 : cell 137 12 6 4 = false := by
  with_reducible
    have q0 : cell 137 11 (6) (4) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_11_6_4
    have q1 : cell 137 11 (7) (4) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_11_7_4
    have q2 : cell 137 11 (5) (4) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_11_5_4
    have q3 : cell 137 11 (6) (5) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_11_6_5
    have q4 : cell 137 11 (6) (3) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_11_6_3
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_12_6_5 : cell 137 12 6 5 = false := by
  with_reducible
    have q0 : cell 137 11 (6) (5) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_11_6_5
    have q1 : cell 137 11 (7) (5) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 11 7 5 (by decide))
    have q2 : cell 137 11 (5) (5) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_11_5_5
    have q3 : cell 137 11 (6) (6) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 11 6 6 (by decide))
    have q4 : cell 137 11 (6) (4) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_11_6_4
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_12_6_6 : cell 137 12 6 6 = false := by
  with_reducible
    have q0 : cell 137 11 (6) (6) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 11 6 6 (by decide))
    have q1 : cell 137 11 (7) (6) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 11 7 6 (by decide))
    have q2 : cell 137 11 (5) (6) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_11_6_5
    have q3 : cell 137 11 (6) (7) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 11 7 6 (by decide))
    have q4 : cell 137 11 (6) (5) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_11_6_5
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_12_7_0 : cell 137 12 7 0 = true := by
  with_reducible
    have q0 : cell 137 11 (7) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_11_7_0
    have q1 : cell 137 11 (8) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_11_8_0
    have q2 : cell 137 11 (6) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_11_6_0
    have q3 : cell 137 11 (7) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_11_7_1
    have q4 : cell 137 11 (7) (-1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_11_7_1
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_12_7_1 : cell 137 12 7 1 = true := by
  with_reducible
    have q0 : cell 137 11 (7) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_11_7_1
    have q1 : cell 137 11 (8) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_11_8_1
    have q2 : cell 137 11 (6) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_11_6_1
    have q3 : cell 137 11 (7) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_11_7_2
    have q4 : cell 137 11 (7) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_11_7_0
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_12_7_2 : cell 137 12 7 2 = false := by
  with_reducible
    have q0 : cell 137 11 (7) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_11_7_2
    have q1 : cell 137 11 (8) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_11_8_2
    have q2 : cell 137 11 (6) (2) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_11_6_2
    have q3 : cell 137 11 (7) (3) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_11_7_3
    have q4 : cell 137 11 (7) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_11_7_1
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_12_7_3 : cell 137 12 7 3 = false := by
  with_reducible
    have q0 : cell 137 11 (7) (3) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_11_7_3
    have q1 : cell 137 11 (8) (3) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_11_8_3
    have q2 : cell 137 11 (6) (3) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_11_6_3
    have q3 : cell 137 11 (7) (4) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_11_7_4
    have q4 : cell 137 11 (7) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_11_7_2
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_12_7_4 : cell 137 12 7 4 = false := by
  with_reducible
    have q0 : cell 137 11 (7) (4) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_11_7_4
    have q1 : cell 137 11 (8) (4) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 11 8 4 (by decide))
    have q2 : cell 137 11 (6) (4) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_11_6_4
    have q3 : cell 137 11 (7) (5) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 11 7 5 (by decide))
    have q4 : cell 137 11 (7) (3) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_11_7_3
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_12_7_5 : cell 137 12 7 5 = false := by
  with_reducible
    have q0 : cell 137 11 (7) (5) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 11 7 5 (by decide))
    have q1 : cell 137 11 (8) (5) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 11 8 5 (by decide))
    have q2 : cell 137 11 (6) (5) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_11_6_5
    have q3 : cell 137 11 (7) (6) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 11 7 6 (by decide))
    have q4 : cell 137 11 (7) (4) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_11_7_4
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_12_8_0 : cell 137 12 8 0 = true := by
  with_reducible
    have q0 : cell 137 11 (8) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_11_8_0
    have q1 : cell 137 11 (9) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_11_9_0
    have q2 : cell 137 11 (7) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_11_7_0
    have q3 : cell 137 11 (8) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_11_8_1
    have q4 : cell 137 11 (8) (-1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_11_8_1
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_12_8_1 : cell 137 12 8 1 = false := by
  with_reducible
    have q0 : cell 137 11 (8) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_11_8_1
    have q1 : cell 137 11 (9) (1) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_11_9_1
    have q2 : cell 137 11 (7) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_11_7_1
    have q3 : cell 137 11 (8) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_11_8_2
    have q4 : cell 137 11 (8) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_11_8_0
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_12_8_2 : cell 137 12 8 2 = true := by
  with_reducible
    have q0 : cell 137 11 (8) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_11_8_2
    have q1 : cell 137 11 (9) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_11_9_2
    have q2 : cell 137 11 (7) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_11_7_2
    have q3 : cell 137 11 (8) (3) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_11_8_3
    have q4 : cell 137 11 (8) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_11_8_1
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_12_8_3 : cell 137 12 8 3 = false := by
  with_reducible
    have q0 : cell 137 11 (8) (3) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_11_8_3
    have q1 : cell 137 11 (9) (3) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 11 9 3 (by decide))
    have q2 : cell 137 11 (7) (3) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_11_7_3
    have q3 : cell 137 11 (8) (4) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 11 8 4 (by decide))
    have q4 : cell 137 11 (8) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_11_8_2
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_12_8_4 : cell 137 12 8 4 = true := by
  with_reducible
    have q0 : cell 137 11 (8) (4) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 11 8 4 (by decide))
    have q1 : cell 137 11 (9) (4) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 11 9 4 (by decide))
    have q2 : cell 137 11 (7) (4) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_11_7_4
    have q3 : cell 137 11 (8) (5) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 11 8 5 (by decide))
    have q4 : cell 137 11 (8) (3) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_11_8_3
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_12_9_0 : cell 137 12 9 0 = false := by
  with_reducible
    have q0 : cell 137 11 (9) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_11_9_0
    have q1 : cell 137 11 (10) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_11_10_0
    have q2 : cell 137 11 (8) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_11_8_0
    have q3 : cell 137 11 (9) (1) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_11_9_1
    have q4 : cell 137 11 (9) (-1) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_11_9_1
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_12_9_1 : cell 137 12 9 1 = false := by
  with_reducible
    have q0 : cell 137 11 (9) (1) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_11_9_1
    have q1 : cell 137 11 (10) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_11_10_1
    have q2 : cell 137 11 (8) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_11_8_1
    have q3 : cell 137 11 (9) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_11_9_2
    have q4 : cell 137 11 (9) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_11_9_0
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_12_9_2 : cell 137 12 9 2 = false := by
  with_reducible
    have q0 : cell 137 11 (9) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_11_9_2
    have q1 : cell 137 11 (10) (2) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 11 10 2 (by decide))
    have q2 : cell 137 11 (8) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_11_8_2
    have q3 : cell 137 11 (9) (3) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 11 9 3 (by decide))
    have q4 : cell 137 11 (9) (1) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_11_9_1
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_12_9_3 : cell 137 12 9 3 = false := by
  with_reducible
    have q0 : cell 137 11 (9) (3) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 11 9 3 (by decide))
    have q1 : cell 137 11 (10) (3) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 11 10 3 (by decide))
    have q2 : cell 137 11 (8) (3) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_11_8_3
    have q3 : cell 137 11 (9) (4) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 11 9 4 (by decide))
    have q4 : cell 137 11 (9) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_11_9_2
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_12_10_0 : cell 137 12 10 0 = true := by
  with_reducible
    have q0 : cell 137 11 (10) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_11_10_0
    have q1 : cell 137 11 (11) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_11_11_0
    have q2 : cell 137 11 (9) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_11_9_0
    have q3 : cell 137 11 (10) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_11_10_1
    have q4 : cell 137 11 (10) (-1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_11_10_1
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_12_10_1 : cell 137 12 10 1 = false := by
  with_reducible
    have q0 : cell 137 11 (10) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_11_10_1
    have q1 : cell 137 11 (11) (1) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 11 11 1 (by decide))
    have q2 : cell 137 11 (9) (1) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_11_9_1
    have q3 : cell 137 11 (10) (2) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 11 10 2 (by decide))
    have q4 : cell 137 11 (10) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_11_10_0
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_12_10_2 : cell 137 12 10 2 = false := by
  with_reducible
    have q0 : cell 137 11 (10) (2) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 11 10 2 (by decide))
    have q1 : cell 137 11 (11) (2) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 11 11 2 (by decide))
    have q2 : cell 137 11 (9) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_11_9_2
    have q3 : cell 137 11 (10) (3) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 11 10 3 (by decide))
    have q4 : cell 137 11 (10) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_11_10_1
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_12_11_0 : cell 137 12 11 0 = false := by
  with_reducible
    have q0 : cell 137 11 (11) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_11_11_0
    have q1 : cell 137 11 (12) (0) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 11 12 0 (by decide))
    have q2 : cell 137 11 (10) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_11_10_0
    have q3 : cell 137 11 (11) (1) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 11 11 1 (by decide))
    have q4 : cell 137 11 (11) (-1) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 11 11 1 (by decide))
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_12_11_1 : cell 137 12 11 1 = false := by
  with_reducible
    have q0 : cell 137 11 (11) (1) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 11 11 1 (by decide))
    have q1 : cell 137 11 (12) (1) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 11 12 1 (by decide))
    have q2 : cell 137 11 (10) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_11_10_1
    have q3 : cell 137 11 (11) (2) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 11 11 2 (by decide))
    have q4 : cell 137 11 (11) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_11_11_0
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_12_12_0 : cell 137 12 12 0 = true := by
  with_reducible
    have q0 : cell 137 11 (12) (0) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 11 12 0 (by decide))
    have q1 : cell 137 11 (13) (0) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 11 13 0 (by decide))
    have q2 : cell 137 11 (11) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_11_11_0
    have q3 : cell 137 11 (12) (1) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 11 12 1 (by decide))
    have q4 : cell 137 11 (12) (-1) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 11 12 1 (by decide))
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_13_0_0 : cell 137 13 0 0 = false := by
  with_reducible
    have q0 : cell 137 12 (0) (0) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_0_0
    have q1 : cell 137 12 (1) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_1_0
    have q2 : cell 137 12 (-1) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_1_0
    have q3 : cell 137 12 (0) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_1_0
    have q4 : cell 137 12 (0) (-1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_1_0
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_13_1_0 : cell 137 13 1 0 = false := by
  with_reducible
    have q0 : cell 137 12 (1) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_1_0
    have q1 : cell 137 12 (2) (0) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_2_0
    have q2 : cell 137 12 (0) (0) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_0_0
    have q3 : cell 137 12 (1) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_1_1
    have q4 : cell 137 12 (1) (-1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_1_1
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_13_1_1 : cell 137 13 1 1 = true := by
  with_reducible
    have q0 : cell 137 12 (1) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_1_1
    have q1 : cell 137 12 (2) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_2_1
    have q2 : cell 137 12 (0) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_1_0
    have q3 : cell 137 12 (1) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_2_1
    have q4 : cell 137 12 (1) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_1_0
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_13_2_0 : cell 137 13 2 0 = false := by
  with_reducible
    have q0 : cell 137 12 (2) (0) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_2_0
    have q1 : cell 137 12 (3) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_3_0
    have q2 : cell 137 12 (1) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_1_0
    have q3 : cell 137 12 (2) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_2_1
    have q4 : cell 137 12 (2) (-1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_2_1
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_13_2_1 : cell 137 13 2 1 = false := by
  with_reducible
    have q0 : cell 137 12 (2) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_2_1
    have q1 : cell 137 12 (3) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_3_1
    have q2 : cell 137 12 (1) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_1_1
    have q3 : cell 137 12 (2) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_2_2
    have q4 : cell 137 12 (2) (0) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_2_0
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_13_2_2 : cell 137 13 2 2 = true := by
  with_reducible
    have q0 : cell 137 12 (2) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_2_2
    have q1 : cell 137 12 (3) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_3_2
    have q2 : cell 137 12 (1) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_2_1
    have q3 : cell 137 12 (2) (3) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_3_2
    have q4 : cell 137 12 (2) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_2_1
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_13_3_0 : cell 137 13 3 0 = false := by
  with_reducible
    have q0 : cell 137 12 (3) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_3_0
    have q1 : cell 137 12 (4) (0) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_4_0
    have q2 : cell 137 12 (2) (0) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_2_0
    have q3 : cell 137 12 (3) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_3_1
    have q4 : cell 137 12 (3) (-1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_3_1
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_13_3_1 : cell 137 13 3 1 = true := by
  with_reducible
    have q0 : cell 137 12 (3) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_3_1
    have q1 : cell 137 12 (4) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_4_1
    have q2 : cell 137 12 (2) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_2_1
    have q3 : cell 137 12 (3) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_3_2
    have q4 : cell 137 12 (3) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_3_0
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_13_3_2 : cell 137 13 3 2 = false := by
  with_reducible
    have q0 : cell 137 12 (3) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_3_2
    have q1 : cell 137 12 (4) (2) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_4_2
    have q2 : cell 137 12 (2) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_2_2
    have q3 : cell 137 12 (3) (3) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_3_3
    have q4 : cell 137 12 (3) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_3_1
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_13_3_3 : cell 137 13 3 3 = true := by
  with_reducible
    have q0 : cell 137 12 (3) (3) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_3_3
    have q1 : cell 137 12 (4) (3) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_4_3
    have q2 : cell 137 12 (2) (3) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_3_2
    have q3 : cell 137 12 (3) (4) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_4_3
    have q4 : cell 137 12 (3) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_3_2
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_13_4_0 : cell 137 13 4 0 = false := by
  with_reducible
    have q0 : cell 137 12 (4) (0) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_4_0
    have q1 : cell 137 12 (5) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_5_0
    have q2 : cell 137 12 (3) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_3_0
    have q3 : cell 137 12 (4) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_4_1
    have q4 : cell 137 12 (4) (-1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_4_1
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_13_4_1 : cell 137 13 4 1 = false := by
  with_reducible
    have q0 : cell 137 12 (4) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_4_1
    have q1 : cell 137 12 (5) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_5_1
    have q2 : cell 137 12 (3) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_3_1
    have q3 : cell 137 12 (4) (2) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_4_2
    have q4 : cell 137 12 (4) (0) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_4_0
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_13_4_2 : cell 137 13 4 2 = false := by
  with_reducible
    have q0 : cell 137 12 (4) (2) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_4_2
    have q1 : cell 137 12 (5) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_5_2
    have q2 : cell 137 12 (3) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_3_2
    have q3 : cell 137 12 (4) (3) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_4_3
    have q4 : cell 137 12 (4) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_4_1
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_13_4_3 : cell 137 13 4 3 = false := by
  with_reducible
    have q0 : cell 137 12 (4) (3) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_4_3
    have q1 : cell 137 12 (5) (3) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_5_3
    have q2 : cell 137 12 (3) (3) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_3_3
    have q3 : cell 137 12 (4) (4) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_4_4
    have q4 : cell 137 12 (4) (2) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_4_2
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_13_4_4 : cell 137 13 4 4 = true := by
  with_reducible
    have q0 : cell 137 12 (4) (4) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_4_4
    have q1 : cell 137 12 (5) (4) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_5_4
    have q2 : cell 137 12 (3) (4) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_4_3
    have q3 : cell 137 12 (4) (5) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_5_4
    have q4 : cell 137 12 (4) (3) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_4_3
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_13_5_0 : cell 137 13 5 0 = false := by
  with_reducible
    have q0 : cell 137 12 (5) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_5_0
    have q1 : cell 137 12 (6) (0) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_6_0
    have q2 : cell 137 12 (4) (0) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_4_0
    have q3 : cell 137 12 (5) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_5_1
    have q4 : cell 137 12 (5) (-1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_5_1
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_13_5_1 : cell 137 13 5 1 = true := by
  with_reducible
    have q0 : cell 137 12 (5) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_5_1
    have q1 : cell 137 12 (6) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_6_1
    have q2 : cell 137 12 (4) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_4_1
    have q3 : cell 137 12 (5) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_5_2
    have q4 : cell 137 12 (5) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_5_0
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_13_5_2 : cell 137 13 5 2 = false := by
  with_reducible
    have q0 : cell 137 12 (5) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_5_2
    have q1 : cell 137 12 (6) (2) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_6_2
    have q2 : cell 137 12 (4) (2) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_4_2
    have q3 : cell 137 12 (5) (3) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_5_3
    have q4 : cell 137 12 (5) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_5_1
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_13_5_3 : cell 137 13 5 3 = true := by
  with_reducible
    have q0 : cell 137 12 (5) (3) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_5_3
    have q1 : cell 137 12 (6) (3) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_6_3
    have q2 : cell 137 12 (4) (3) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_4_3
    have q3 : cell 137 12 (5) (4) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_5_4
    have q4 : cell 137 12 (5) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_5_2
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_13_5_4 : cell 137 13 5 4 = true := by
  with_reducible
    have q0 : cell 137 12 (5) (4) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_5_4
    have q1 : cell 137 12 (6) (4) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_6_4
    have q2 : cell 137 12 (4) (4) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_4_4
    have q3 : cell 137 12 (5) (5) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_5_5
    have q4 : cell 137 12 (5) (3) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_5_3
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_13_5_5 : cell 137 13 5 5 = true := by
  with_reducible
    have q0 : cell 137 12 (5) (5) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_5_5
    have q1 : cell 137 12 (6) (5) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_6_5
    have q2 : cell 137 12 (4) (5) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_5_4
    have q3 : cell 137 12 (5) (6) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_6_5
    have q4 : cell 137 12 (5) (4) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_5_4
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_13_6_0 : cell 137 13 6 0 = true := by
  with_reducible
    have q0 : cell 137 12 (6) (0) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_6_0
    have q1 : cell 137 12 (7) (0) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_7_0
    have q2 : cell 137 12 (5) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_5_0
    have q3 : cell 137 12 (6) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_6_1
    have q4 : cell 137 12 (6) (-1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_6_1
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_13_6_1 : cell 137 13 6 1 = false := by
  with_reducible
    have q0 : cell 137 12 (6) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_6_1
    have q1 : cell 137 12 (7) (1) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_7_1
    have q2 : cell 137 12 (5) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_5_1
    have q3 : cell 137 12 (6) (2) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_6_2
    have q4 : cell 137 12 (6) (0) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_6_0
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_13_6_2 : cell 137 13 6 2 = false := by
  with_reducible
    have q0 : cell 137 12 (6) (2) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_6_2
    have q1 : cell 137 12 (7) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_7_2
    have q2 : cell 137 12 (5) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_5_2
    have q3 : cell 137 12 (6) (3) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_6_3
    have q4 : cell 137 12 (6) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_6_1
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_13_6_3 : cell 137 13 6 3 = false := by
  with_reducible
    have q0 : cell 137 12 (6) (3) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_6_3
    have q1 : cell 137 12 (7) (3) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_7_3
    have q2 : cell 137 12 (5) (3) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_5_3
    have q3 : cell 137 12 (6) (4) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_6_4
    have q4 : cell 137 12 (6) (2) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_6_2
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_13_6_4 : cell 137 13 6 4 = true := by
  with_reducible
    have q0 : cell 137 12 (6) (4) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_6_4
    have q1 : cell 137 12 (7) (4) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_7_4
    have q2 : cell 137 12 (5) (4) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_5_4
    have q3 : cell 137 12 (6) (5) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_6_5
    have q4 : cell 137 12 (6) (3) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_6_3
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_13_6_5 : cell 137 13 6 5 = true := by
  with_reducible
    have q0 : cell 137 12 (6) (5) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_6_5
    have q1 : cell 137 12 (7) (5) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_7_5
    have q2 : cell 137 12 (5) (5) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_5_5
    have q3 : cell 137 12 (6) (6) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_6_6
    have q4 : cell 137 12 (6) (4) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_6_4
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_13_6_6 : cell 137 13 6 6 = true := by
  with_reducible
    have q0 : cell 137 12 (6) (6) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_6_6
    have q1 : cell 137 12 (7) (6) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 12 7 6 (by decide))
    have q2 : cell 137 12 (5) (6) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_6_5
    have q3 : cell 137 12 (6) (7) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 12 7 6 (by decide))
    have q4 : cell 137 12 (6) (5) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_6_5
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_13_7_0 : cell 137 13 7 0 = false := by
  with_reducible
    have q0 : cell 137 12 (7) (0) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_7_0
    have q1 : cell 137 12 (8) (0) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_8_0
    have q2 : cell 137 12 (6) (0) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_6_0
    have q3 : cell 137 12 (7) (1) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_7_1
    have q4 : cell 137 12 (7) (-1) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_7_1
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_13_7_1 : cell 137 13 7 1 = true := by
  with_reducible
    have q0 : cell 137 12 (7) (1) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_7_1
    have q1 : cell 137 12 (8) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_8_1
    have q2 : cell 137 12 (6) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_6_1
    have q3 : cell 137 12 (7) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_7_2
    have q4 : cell 137 12 (7) (0) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_7_0
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_13_7_2 : cell 137 13 7 2 = false := by
  with_reducible
    have q0 : cell 137 12 (7) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_7_2
    have q1 : cell 137 12 (8) (2) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_8_2
    have q2 : cell 137 12 (6) (2) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_6_2
    have q3 : cell 137 12 (7) (3) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_7_3
    have q4 : cell 137 12 (7) (1) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_7_1
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_13_7_3 : cell 137 13 7 3 = true := by
  with_reducible
    have q0 : cell 137 12 (7) (3) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_7_3
    have q1 : cell 137 12 (8) (3) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_8_3
    have q2 : cell 137 12 (6) (3) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_6_3
    have q3 : cell 137 12 (7) (4) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_7_4
    have q4 : cell 137 12 (7) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_7_2
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_13_7_4 : cell 137 13 7 4 = false := by
  with_reducible
    have q0 : cell 137 12 (7) (4) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_7_4
    have q1 : cell 137 12 (8) (4) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_8_4
    have q2 : cell 137 12 (6) (4) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_6_4
    have q3 : cell 137 12 (7) (5) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_7_5
    have q4 : cell 137 12 (7) (3) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_7_3
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_13_7_5 : cell 137 13 7 5 = true := by
  with_reducible
    have q0 : cell 137 12 (7) (5) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_7_5
    have q1 : cell 137 12 (8) (5) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 12 8 5 (by decide))
    have q2 : cell 137 12 (6) (5) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_6_5
    have q3 : cell 137 12 (7) (6) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 12 7 6 (by decide))
    have q4 : cell 137 12 (7) (4) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_7_4
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_13_7_6 : cell 137 13 7 6 = true := by
  with_reducible
    have q0 : cell 137 12 (7) (6) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 12 7 6 (by decide))
    have q1 : cell 137 12 (8) (6) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 12 8 6 (by decide))
    have q2 : cell 137 12 (6) (6) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_6_6
    have q3 : cell 137 12 (7) (7) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 12 7 7 (by decide))
    have q4 : cell 137 12 (7) (5) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_7_5
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_13_8_0 : cell 137 13 8 0 = true := by
  with_reducible
    have q0 : cell 137 12 (8) (0) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_8_0
    have q1 : cell 137 12 (9) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_9_0
    have q2 : cell 137 12 (7) (0) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_7_0
    have q3 : cell 137 12 (8) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_8_1
    have q4 : cell 137 12 (8) (-1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_8_1
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_13_8_1 : cell 137 13 8 1 = false := by
  with_reducible
    have q0 : cell 137 12 (8) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_8_1
    have q1 : cell 137 12 (9) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_9_1
    have q2 : cell 137 12 (7) (1) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_7_1
    have q3 : cell 137 12 (8) (2) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_8_2
    have q4 : cell 137 12 (8) (0) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_8_0
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_13_8_2 : cell 137 13 8 2 = false := by
  with_reducible
    have q0 : cell 137 12 (8) (2) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_8_2
    have q1 : cell 137 12 (9) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_9_2
    have q2 : cell 137 12 (7) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_7_2
    have q3 : cell 137 12 (8) (3) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_8_3
    have q4 : cell 137 12 (8) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_8_1
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_13_8_3 : cell 137 13 8 3 = false := by
  with_reducible
    have q0 : cell 137 12 (8) (3) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_8_3
    have q1 : cell 137 12 (9) (3) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_9_3
    have q2 : cell 137 12 (7) (3) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_7_3
    have q3 : cell 137 12 (8) (4) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_8_4
    have q4 : cell 137 12 (8) (2) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_8_2
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_13_8_4 : cell 137 13 8 4 = false := by
  with_reducible
    have q0 : cell 137 12 (8) (4) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_8_4
    have q1 : cell 137 12 (9) (4) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 12 9 4 (by decide))
    have q2 : cell 137 12 (7) (4) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_7_4
    have q3 : cell 137 12 (8) (5) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 12 8 5 (by decide))
    have q4 : cell 137 12 (8) (3) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_8_3
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_13_8_5 : cell 137 13 8 5 = false := by
  with_reducible
    have q0 : cell 137 12 (8) (5) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 12 8 5 (by decide))
    have q1 : cell 137 12 (9) (5) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 12 9 5 (by decide))
    have q2 : cell 137 12 (7) (5) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_7_5
    have q3 : cell 137 12 (8) (6) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 12 8 6 (by decide))
    have q4 : cell 137 12 (8) (4) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_8_4
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_13_9_0 : cell 137 13 9 0 = false := by
  with_reducible
    have q0 : cell 137 12 (9) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_9_0
    have q1 : cell 137 12 (10) (0) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_10_0
    have q2 : cell 137 12 (8) (0) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_8_0
    have q3 : cell 137 12 (9) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_9_1
    have q4 : cell 137 12 (9) (-1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_9_1
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_13_9_1 : cell 137 13 9 1 = true := by
  with_reducible
    have q0 : cell 137 12 (9) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_9_1
    have q1 : cell 137 12 (10) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_10_1
    have q2 : cell 137 12 (8) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_8_1
    have q3 : cell 137 12 (9) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_9_2
    have q4 : cell 137 12 (9) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_9_0
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_13_9_2 : cell 137 13 9 2 = false := by
  with_reducible
    have q0 : cell 137 12 (9) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_9_2
    have q1 : cell 137 12 (10) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_10_2
    have q2 : cell 137 12 (8) (2) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_8_2
    have q3 : cell 137 12 (9) (3) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_9_3
    have q4 : cell 137 12 (9) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_9_1
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_13_9_3 : cell 137 13 9 3 = true := by
  with_reducible
    have q0 : cell 137 12 (9) (3) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_9_3
    have q1 : cell 137 12 (10) (3) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 12 10 3 (by decide))
    have q2 : cell 137 12 (8) (3) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_8_3
    have q3 : cell 137 12 (9) (4) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 12 9 4 (by decide))
    have q4 : cell 137 12 (9) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_9_2
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_13_9_4 : cell 137 13 9 4 = false := by
  with_reducible
    have q0 : cell 137 12 (9) (4) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 12 9 4 (by decide))
    have q1 : cell 137 12 (10) (4) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 12 10 4 (by decide))
    have q2 : cell 137 12 (8) (4) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_8_4
    have q3 : cell 137 12 (9) (5) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 12 9 5 (by decide))
    have q4 : cell 137 12 (9) (3) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_9_3
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_13_10_0 : cell 137 13 10 0 = false := by
  with_reducible
    have q0 : cell 137 12 (10) (0) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_10_0
    have q1 : cell 137 12 (11) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_11_0
    have q2 : cell 137 12 (9) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_9_0
    have q3 : cell 137 12 (10) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_10_1
    have q4 : cell 137 12 (10) (-1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_10_1
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_13_10_1 : cell 137 13 10 1 = false := by
  with_reducible
    have q0 : cell 137 12 (10) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_10_1
    have q1 : cell 137 12 (11) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_11_1
    have q2 : cell 137 12 (9) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_9_1
    have q3 : cell 137 12 (10) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_10_2
    have q4 : cell 137 12 (10) (0) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_10_0
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_13_10_2 : cell 137 13 10 2 = true := by
  with_reducible
    have q0 : cell 137 12 (10) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_10_2
    have q1 : cell 137 12 (11) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 12 11 2 (by decide))
    have q2 : cell 137 12 (9) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_9_2
    have q3 : cell 137 12 (10) (3) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 12 10 3 (by decide))
    have q4 : cell 137 12 (10) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_10_1
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_13_10_3 : cell 137 13 10 3 = true := by
  with_reducible
    have q0 : cell 137 12 (10) (3) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 12 10 3 (by decide))
    have q1 : cell 137 12 (11) (3) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 12 11 3 (by decide))
    have q2 : cell 137 12 (9) (3) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_9_3
    have q3 : cell 137 12 (10) (4) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 12 10 4 (by decide))
    have q4 : cell 137 12 (10) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_10_2
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_13_11_0 : cell 137 13 11 0 = false := by
  with_reducible
    have q0 : cell 137 12 (11) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_11_0
    have q1 : cell 137 12 (12) (0) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_12_0
    have q2 : cell 137 12 (10) (0) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_10_0
    have q3 : cell 137 12 (11) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_11_1
    have q4 : cell 137 12 (11) (-1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_11_1
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_13_11_1 : cell 137 13 11 1 = true := by
  with_reducible
    have q0 : cell 137 12 (11) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_11_1
    have q1 : cell 137 12 (12) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 12 12 1 (by decide))
    have q2 : cell 137 12 (10) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_10_1
    have q3 : cell 137 12 (11) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 12 11 2 (by decide))
    have q4 : cell 137 12 (11) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_11_0
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_13_11_2 : cell 137 13 11 2 = true := by
  with_reducible
    have q0 : cell 137 12 (11) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 12 11 2 (by decide))
    have q1 : cell 137 12 (12) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 12 12 2 (by decide))
    have q2 : cell 137 12 (10) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_10_2
    have q3 : cell 137 12 (11) (3) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 12 11 3 (by decide))
    have q4 : cell 137 12 (11) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_11_1
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_13_12_0 : cell 137 13 12 0 = false := by
  with_reducible
    have q0 : cell 137 12 (12) (0) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_12_0
    have q1 : cell 137 12 (13) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 12 13 0 (by decide))
    have q2 : cell 137 12 (11) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_11_0
    have q3 : cell 137 12 (12) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 12 12 1 (by decide))
    have q4 : cell 137 12 (12) (-1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 12 12 1 (by decide))
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_13_12_1 : cell 137 13 12 1 = false := by
  with_reducible
    have q0 : cell 137 12 (12) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 12 12 1 (by decide))
    have q1 : cell 137 12 (13) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 12 13 1 (by decide))
    have q2 : cell 137 12 (11) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_11_1
    have q3 : cell 137 12 (12) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 12 12 2 (by decide))
    have q4 : cell 137 12 (12) (0) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_12_0
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_13_13_0 : cell 137 13 13 0 = false := by
  with_reducible
    have q0 : cell 137 12 (13) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 12 13 0 (by decide))
    have q1 : cell 137 12 (14) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 12 14 0 (by decide))
    have q2 : cell 137 12 (12) (0) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_12_12_0
    have q3 : cell 137 12 (13) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 12 13 1 (by decide))
    have q4 : cell 137 12 (13) (-1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 12 13 1 (by decide))
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_14_0_0 : cell 137 14 0 0 = true := by
  with_reducible
    have q0 : cell 137 13 (0) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_0_0
    have q1 : cell 137 13 (1) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_1_0
    have q2 : cell 137 13 (-1) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_1_0
    have q3 : cell 137 13 (0) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_1_0
    have q4 : cell 137 13 (0) (-1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_1_0
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_14_1_0 : cell 137 14 1 0 = false := by
  with_reducible
    have q0 : cell 137 13 (1) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_1_0
    have q1 : cell 137 13 (2) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_2_0
    have q2 : cell 137 13 (0) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_0_0
    have q3 : cell 137 13 (1) (1) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_1_1
    have q4 : cell 137 13 (1) (-1) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_1_1
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_14_1_1 : cell 137 14 1 1 = false := by
  with_reducible
    have q0 : cell 137 13 (1) (1) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_1_1
    have q1 : cell 137 13 (2) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_2_1
    have q2 : cell 137 13 (0) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_1_0
    have q3 : cell 137 13 (1) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_2_1
    have q4 : cell 137 13 (1) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_1_0
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_14_2_0 : cell 137 14 2 0 = true := by
  with_reducible
    have q0 : cell 137 13 (2) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_2_0
    have q1 : cell 137 13 (3) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_3_0
    have q2 : cell 137 13 (1) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_1_0
    have q3 : cell 137 13 (2) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_2_1
    have q4 : cell 137 13 (2) (-1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_2_1
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_14_2_1 : cell 137 14 2 1 = false := by
  with_reducible
    have q0 : cell 137 13 (2) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_2_1
    have q1 : cell 137 13 (3) (1) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_3_1
    have q2 : cell 137 13 (1) (1) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_1_1
    have q3 : cell 137 13 (2) (2) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_2_2
    have q4 : cell 137 13 (2) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_2_0
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_14_2_2 : cell 137 14 2 2 = false := by
  with_reducible
    have q0 : cell 137 13 (2) (2) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_2_2
    have q1 : cell 137 13 (3) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_3_2
    have q2 : cell 137 13 (1) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_2_1
    have q3 : cell 137 13 (2) (3) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_3_2
    have q4 : cell 137 13 (2) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_2_1
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_14_3_0 : cell 137 14 3 0 = false := by
  with_reducible
    have q0 : cell 137 13 (3) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_3_0
    have q1 : cell 137 13 (4) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_4_0
    have q2 : cell 137 13 (2) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_2_0
    have q3 : cell 137 13 (3) (1) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_3_1
    have q4 : cell 137 13 (3) (-1) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_3_1
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_14_3_1 : cell 137 14 3 1 = false := by
  with_reducible
    have q0 : cell 137 13 (3) (1) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_3_1
    have q1 : cell 137 13 (4) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_4_1
    have q2 : cell 137 13 (2) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_2_1
    have q3 : cell 137 13 (3) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_3_2
    have q4 : cell 137 13 (3) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_3_0
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_14_3_2 : cell 137 14 3 2 = false := by
  with_reducible
    have q0 : cell 137 13 (3) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_3_2
    have q1 : cell 137 13 (4) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_4_2
    have q2 : cell 137 13 (2) (2) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_2_2
    have q3 : cell 137 13 (3) (3) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_3_3
    have q4 : cell 137 13 (3) (1) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_3_1
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_14_3_3 : cell 137 14 3 3 = false := by
  with_reducible
    have q0 : cell 137 13 (3) (3) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_3_3
    have q1 : cell 137 13 (4) (3) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_4_3
    have q2 : cell 137 13 (2) (3) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_3_2
    have q3 : cell 137 13 (3) (4) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_4_3
    have q4 : cell 137 13 (3) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_3_2
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_14_4_0 : cell 137 14 4 0 = true := by
  with_reducible
    have q0 : cell 137 13 (4) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_4_0
    have q1 : cell 137 13 (5) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_5_0
    have q2 : cell 137 13 (3) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_3_0
    have q3 : cell 137 13 (4) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_4_1
    have q4 : cell 137 13 (4) (-1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_4_1
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_14_4_1 : cell 137 14 4 1 = false := by
  with_reducible
    have q0 : cell 137 13 (4) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_4_1
    have q1 : cell 137 13 (5) (1) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_5_1
    have q2 : cell 137 13 (3) (1) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_3_1
    have q3 : cell 137 13 (4) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_4_2
    have q4 : cell 137 13 (4) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_4_0
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_14_4_2 : cell 137 14 4 2 = true := by
  with_reducible
    have q0 : cell 137 13 (4) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_4_2
    have q1 : cell 137 13 (5) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_5_2
    have q2 : cell 137 13 (3) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_3_2
    have q3 : cell 137 13 (4) (3) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_4_3
    have q4 : cell 137 13 (4) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_4_1
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_14_4_3 : cell 137 14 4 3 = false := by
  with_reducible
    have q0 : cell 137 13 (4) (3) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_4_3
    have q1 : cell 137 13 (5) (3) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_5_3
    have q2 : cell 137 13 (3) (3) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_3_3
    have q3 : cell 137 13 (4) (4) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_4_4
    have q4 : cell 137 13 (4) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_4_2
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_14_4_4 : cell 137 14 4 4 = false := by
  with_reducible
    have q0 : cell 137 13 (4) (4) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_4_4
    have q1 : cell 137 13 (5) (4) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_5_4
    have q2 : cell 137 13 (3) (4) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_4_3
    have q3 : cell 137 13 (4) (5) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_5_4
    have q4 : cell 137 13 (4) (3) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_4_3
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_14_5_0 : cell 137 14 5 0 = false := by
  with_reducible
    have q0 : cell 137 13 (5) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_5_0
    have q1 : cell 137 13 (6) (0) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_6_0
    have q2 : cell 137 13 (4) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_4_0
    have q3 : cell 137 13 (5) (1) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_5_1
    have q4 : cell 137 13 (5) (-1) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_5_1
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_14_5_1 : cell 137 14 5 1 = false := by
  with_reducible
    have q0 : cell 137 13 (5) (1) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_5_1
    have q1 : cell 137 13 (6) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_6_1
    have q2 : cell 137 13 (4) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_4_1
    have q3 : cell 137 13 (5) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_5_2
    have q4 : cell 137 13 (5) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_5_0
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_14_5_2 : cell 137 14 5 2 = false := by
  with_reducible
    have q0 : cell 137 13 (5) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_5_2
    have q1 : cell 137 13 (6) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_6_2
    have q2 : cell 137 13 (4) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_4_2
    have q3 : cell 137 13 (5) (3) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_5_3
    have q4 : cell 137 13 (5) (1) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_5_1
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_14_5_3 : cell 137 14 5 3 = true := by
  with_reducible
    have q0 : cell 137 13 (5) (3) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_5_3
    have q1 : cell 137 13 (6) (3) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_6_3
    have q2 : cell 137 13 (4) (3) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_4_3
    have q3 : cell 137 13 (5) (4) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_5_4
    have q4 : cell 137 13 (5) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_5_2
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_14_5_4 : cell 137 14 5 4 = false := by
  with_reducible
    have q0 : cell 137 13 (5) (4) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_5_4
    have q1 : cell 137 13 (6) (4) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_6_4
    have q2 : cell 137 13 (4) (4) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_4_4
    have q3 : cell 137 13 (5) (5) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_5_5
    have q4 : cell 137 13 (5) (3) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_5_3
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_14_5_5 : cell 137 14 5 5 = false := by
  with_reducible
    have q0 : cell 137 13 (5) (5) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_5_5
    have q1 : cell 137 13 (6) (5) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_6_5
    have q2 : cell 137 13 (4) (5) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_5_4
    have q3 : cell 137 13 (5) (6) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_6_5
    have q4 : cell 137 13 (5) (4) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_5_4
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_14_6_0 : cell 137 14 6 0 = false := by
  with_reducible
    have q0 : cell 137 13 (6) (0) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_6_0
    have q1 : cell 137 13 (7) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_7_0
    have q2 : cell 137 13 (5) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_5_0
    have q3 : cell 137 13 (6) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_6_1
    have q4 : cell 137 13 (6) (-1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_6_1
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_14_6_1 : cell 137 14 6 1 = false := by
  with_reducible
    have q0 : cell 137 13 (6) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_6_1
    have q1 : cell 137 13 (7) (1) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_7_1
    have q2 : cell 137 13 (5) (1) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_5_1
    have q3 : cell 137 13 (6) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_6_2
    have q4 : cell 137 13 (6) (0) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_6_0
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_14_6_2 : cell 137 14 6 2 = true := by
  with_reducible
    have q0 : cell 137 13 (6) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_6_2
    have q1 : cell 137 13 (7) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_7_2
    have q2 : cell 137 13 (5) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_5_2
    have q3 : cell 137 13 (6) (3) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_6_3
    have q4 : cell 137 13 (6) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_6_1
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_14_6_3 : cell 137 14 6 3 = false := by
  with_reducible
    have q0 : cell 137 13 (6) (3) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_6_3
    have q1 : cell 137 13 (7) (3) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_7_3
    have q2 : cell 137 13 (5) (3) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_5_3
    have q3 : cell 137 13 (6) (4) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_6_4
    have q4 : cell 137 13 (6) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_6_2
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_14_6_4 : cell 137 14 6 4 = false := by
  with_reducible
    have q0 : cell 137 13 (6) (4) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_6_4
    have q1 : cell 137 13 (7) (4) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_7_4
    have q2 : cell 137 13 (5) (4) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_5_4
    have q3 : cell 137 13 (6) (5) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_6_5
    have q4 : cell 137 13 (6) (3) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_6_3
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_14_6_5 : cell 137 14 6 5 = false := by
  with_reducible
    have q0 : cell 137 13 (6) (5) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_6_5
    have q1 : cell 137 13 (7) (5) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_7_5
    have q2 : cell 137 13 (5) (5) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_5_5
    have q3 : cell 137 13 (6) (6) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_6_6
    have q4 : cell 137 13 (6) (4) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_6_4
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_14_6_6 : cell 137 14 6 6 = false := by
  with_reducible
    have q0 : cell 137 13 (6) (6) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_6_6
    have q1 : cell 137 13 (7) (6) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_7_6
    have q2 : cell 137 13 (5) (6) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_6_5
    have q3 : cell 137 13 (6) (7) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_7_6
    have q4 : cell 137 13 (6) (5) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_6_5
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_14_7_0 : cell 137 14 7 0 = false := by
  with_reducible
    have q0 : cell 137 13 (7) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_7_0
    have q1 : cell 137 13 (8) (0) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_8_0
    have q2 : cell 137 13 (6) (0) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_6_0
    have q3 : cell 137 13 (7) (1) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_7_1
    have q4 : cell 137 13 (7) (-1) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_7_1
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_14_7_1 : cell 137 14 7 1 = false := by
  with_reducible
    have q0 : cell 137 13 (7) (1) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_7_1
    have q1 : cell 137 13 (8) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_8_1
    have q2 : cell 137 13 (6) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_6_1
    have q3 : cell 137 13 (7) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_7_2
    have q4 : cell 137 13 (7) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_7_0
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_14_7_2 : cell 137 14 7 2 = false := by
  with_reducible
    have q0 : cell 137 13 (7) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_7_2
    have q1 : cell 137 13 (8) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_8_2
    have q2 : cell 137 13 (6) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_6_2
    have q3 : cell 137 13 (7) (3) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_7_3
    have q4 : cell 137 13 (7) (1) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_7_1
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_14_7_3 : cell 137 14 7 3 = false := by
  with_reducible
    have q0 : cell 137 13 (7) (3) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_7_3
    have q1 : cell 137 13 (8) (3) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_8_3
    have q2 : cell 137 13 (6) (3) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_6_3
    have q3 : cell 137 13 (7) (4) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_7_4
    have q4 : cell 137 13 (7) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_7_2
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_14_7_4 : cell 137 14 7 4 = false := by
  with_reducible
    have q0 : cell 137 13 (7) (4) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_7_4
    have q1 : cell 137 13 (8) (4) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_8_4
    have q2 : cell 137 13 (6) (4) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_6_4
    have q3 : cell 137 13 (7) (5) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_7_5
    have q4 : cell 137 13 (7) (3) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_7_3
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_14_7_5 : cell 137 14 7 5 = false := by
  with_reducible
    have q0 : cell 137 13 (7) (5) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_7_5
    have q1 : cell 137 13 (8) (5) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_8_5
    have q2 : cell 137 13 (6) (5) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_6_5
    have q3 : cell 137 13 (7) (6) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_7_6
    have q4 : cell 137 13 (7) (4) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_7_4
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_14_7_6 : cell 137 14 7 6 = false := by
  with_reducible
    have q0 : cell 137 13 (7) (6) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_7_6
    have q1 : cell 137 13 (8) (6) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 13 8 6 (by decide))
    have q2 : cell 137 13 (6) (6) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_6_6
    have q3 : cell 137 13 (7) (7) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 13 7 7 (by decide))
    have q4 : cell 137 13 (7) (5) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_7_5
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_14_7_7 : cell 137 14 7 7 = false := by
  with_reducible
    have q0 : cell 137 13 (7) (7) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 13 7 7 (by decide))
    have q1 : cell 137 13 (8) (7) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 13 8 7 (by decide))
    have q2 : cell 137 13 (6) (7) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_7_6
    have q3 : cell 137 13 (7) (8) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 13 8 7 (by decide))
    have q4 : cell 137 13 (7) (6) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_7_6
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_14_8_0 : cell 137 14 8 0 = false := by
  with_reducible
    have q0 : cell 137 13 (8) (0) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_8_0
    have q1 : cell 137 13 (9) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_9_0
    have q2 : cell 137 13 (7) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_7_0
    have q3 : cell 137 13 (8) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_8_1
    have q4 : cell 137 13 (8) (-1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_8_1
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_14_8_1 : cell 137 14 8 1 = false := by
  with_reducible
    have q0 : cell 137 13 (8) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_8_1
    have q1 : cell 137 13 (9) (1) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_9_1
    have q2 : cell 137 13 (7) (1) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_7_1
    have q3 : cell 137 13 (8) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_8_2
    have q4 : cell 137 13 (8) (0) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_8_0
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_14_8_2 : cell 137 14 8 2 = true := by
  with_reducible
    have q0 : cell 137 13 (8) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_8_2
    have q1 : cell 137 13 (9) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_9_2
    have q2 : cell 137 13 (7) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_7_2
    have q3 : cell 137 13 (8) (3) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_8_3
    have q4 : cell 137 13 (8) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_8_1
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_14_8_3 : cell 137 14 8 3 = false := by
  with_reducible
    have q0 : cell 137 13 (8) (3) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_8_3
    have q1 : cell 137 13 (9) (3) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_9_3
    have q2 : cell 137 13 (7) (3) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_7_3
    have q3 : cell 137 13 (8) (4) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_8_4
    have q4 : cell 137 13 (8) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_8_2
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_14_8_4 : cell 137 14 8 4 = true := by
  with_reducible
    have q0 : cell 137 13 (8) (4) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_8_4
    have q1 : cell 137 13 (9) (4) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_9_4
    have q2 : cell 137 13 (7) (4) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_7_4
    have q3 : cell 137 13 (8) (5) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_8_5
    have q4 : cell 137 13 (8) (3) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_8_3
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_14_8_5 : cell 137 14 8 5 = false := by
  with_reducible
    have q0 : cell 137 13 (8) (5) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_8_5
    have q1 : cell 137 13 (9) (5) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 13 9 5 (by decide))
    have q2 : cell 137 13 (7) (5) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_7_5
    have q3 : cell 137 13 (8) (6) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 13 8 6 (by decide))
    have q4 : cell 137 13 (8) (4) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_8_4
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_14_8_6 : cell 137 14 8 6 = true := by
  with_reducible
    have q0 : cell 137 13 (8) (6) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 13 8 6 (by decide))
    have q1 : cell 137 13 (9) (6) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 13 9 6 (by decide))
    have q2 : cell 137 13 (7) (6) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_7_6
    have q3 : cell 137 13 (8) (7) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 13 8 7 (by decide))
    have q4 : cell 137 13 (8) (5) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_8_5
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_14_9_0 : cell 137 14 9 0 = false := by
  with_reducible
    have q0 : cell 137 13 (9) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_9_0
    have q1 : cell 137 13 (10) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_10_0
    have q2 : cell 137 13 (8) (0) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_8_0
    have q3 : cell 137 13 (9) (1) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_9_1
    have q4 : cell 137 13 (9) (-1) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_9_1
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_14_9_1 : cell 137 14 9 1 = false := by
  with_reducible
    have q0 : cell 137 13 (9) (1) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_9_1
    have q1 : cell 137 13 (10) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_10_1
    have q2 : cell 137 13 (8) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_8_1
    have q3 : cell 137 13 (9) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_9_2
    have q4 : cell 137 13 (9) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_9_0
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_14_9_2 : cell 137 14 9 2 = false := by
  with_reducible
    have q0 : cell 137 13 (9) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_9_2
    have q1 : cell 137 13 (10) (2) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_10_2
    have q2 : cell 137 13 (8) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_8_2
    have q3 : cell 137 13 (9) (3) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_9_3
    have q4 : cell 137 13 (9) (1) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_9_1
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_14_9_3 : cell 137 14 9 3 = true := by
  with_reducible
    have q0 : cell 137 13 (9) (3) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_9_3
    have q1 : cell 137 13 (10) (3) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_10_3
    have q2 : cell 137 13 (8) (3) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_8_3
    have q3 : cell 137 13 (9) (4) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_9_4
    have q4 : cell 137 13 (9) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_9_2
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_14_9_4 : cell 137 14 9 4 = false := by
  with_reducible
    have q0 : cell 137 13 (9) (4) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_9_4
    have q1 : cell 137 13 (10) (4) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 13 10 4 (by decide))
    have q2 : cell 137 13 (8) (4) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_8_4
    have q3 : cell 137 13 (9) (5) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 13 9 5 (by decide))
    have q4 : cell 137 13 (9) (3) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_9_3
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_14_9_5 : cell 137 14 9 5 = false := by
  with_reducible
    have q0 : cell 137 13 (9) (5) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 13 9 5 (by decide))
    have q1 : cell 137 13 (10) (5) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 13 10 5 (by decide))
    have q2 : cell 137 13 (8) (5) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_8_5
    have q3 : cell 137 13 (9) (6) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 13 9 6 (by decide))
    have q4 : cell 137 13 (9) (4) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_9_4
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_14_10_0 : cell 137 14 10 0 = true := by
  with_reducible
    have q0 : cell 137 13 (10) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_10_0
    have q1 : cell 137 13 (11) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_11_0
    have q2 : cell 137 13 (9) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_9_0
    have q3 : cell 137 13 (10) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_10_1
    have q4 : cell 137 13 (10) (-1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_10_1
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_14_10_1 : cell 137 14 10 1 = false := by
  with_reducible
    have q0 : cell 137 13 (10) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_10_1
    have q1 : cell 137 13 (11) (1) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_11_1
    have q2 : cell 137 13 (9) (1) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_9_1
    have q3 : cell 137 13 (10) (2) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_10_2
    have q4 : cell 137 13 (10) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_10_0
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_14_10_2 : cell 137 14 10 2 = false := by
  with_reducible
    have q0 : cell 137 13 (10) (2) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_10_2
    have q1 : cell 137 13 (11) (2) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_11_2
    have q2 : cell 137 13 (9) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_9_2
    have q3 : cell 137 13 (10) (3) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_10_3
    have q4 : cell 137 13 (10) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_10_1
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_14_10_3 : cell 137 14 10 3 = false := by
  with_reducible
    have q0 : cell 137 13 (10) (3) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_10_3
    have q1 : cell 137 13 (11) (3) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 13 11 3 (by decide))
    have q2 : cell 137 13 (9) (3) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_9_3
    have q3 : cell 137 13 (10) (4) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 13 10 4 (by decide))
    have q4 : cell 137 13 (10) (2) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_10_2
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_14_10_4 : cell 137 14 10 4 = true := by
  with_reducible
    have q0 : cell 137 13 (10) (4) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 13 10 4 (by decide))
    have q1 : cell 137 13 (11) (4) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 13 11 4 (by decide))
    have q2 : cell 137 13 (9) (4) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_9_4
    have q3 : cell 137 13 (10) (5) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 13 10 5 (by decide))
    have q4 : cell 137 13 (10) (3) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_10_3
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_14_11_0 : cell 137 14 11 0 = false := by
  with_reducible
    have q0 : cell 137 13 (11) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_11_0
    have q1 : cell 137 13 (12) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_12_0
    have q2 : cell 137 13 (10) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_10_0
    have q3 : cell 137 13 (11) (1) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_11_1
    have q4 : cell 137 13 (11) (-1) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_11_1
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_14_11_1 : cell 137 14 11 1 = true := by
  with_reducible
    have q0 : cell 137 13 (11) (1) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_11_1
    have q1 : cell 137 13 (12) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_12_1
    have q2 : cell 137 13 (10) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_10_1
    have q3 : cell 137 13 (11) (2) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_11_2
    have q4 : cell 137 13 (11) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_11_0
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_14_11_2 : cell 137 14 11 2 = false := by
  with_reducible
    have q0 : cell 137 13 (11) (2) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_11_2
    have q1 : cell 137 13 (12) (2) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 13 12 2 (by decide))
    have q2 : cell 137 13 (10) (2) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_10_2
    have q3 : cell 137 13 (11) (3) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 13 11 3 (by decide))
    have q4 : cell 137 13 (11) (1) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_11_1
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_14_11_3 : cell 137 14 11 3 = false := by
  with_reducible
    have q0 : cell 137 13 (11) (3) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 13 11 3 (by decide))
    have q1 : cell 137 13 (12) (3) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 13 12 3 (by decide))
    have q2 : cell 137 13 (10) (3) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_10_3
    have q3 : cell 137 13 (11) (4) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 13 11 4 (by decide))
    have q4 : cell 137 13 (11) (2) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_11_2
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_14_12_0 : cell 137 14 12 0 = true := by
  with_reducible
    have q0 : cell 137 13 (12) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_12_0
    have q1 : cell 137 13 (13) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_13_0
    have q2 : cell 137 13 (11) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_11_0
    have q3 : cell 137 13 (12) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_12_1
    have q4 : cell 137 13 (12) (-1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_12_1
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_14_12_1 : cell 137 14 12 1 = false := by
  with_reducible
    have q0 : cell 137 13 (12) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_12_1
    have q1 : cell 137 13 (13) (1) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 13 13 1 (by decide))
    have q2 : cell 137 13 (11) (1) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_11_1
    have q3 : cell 137 13 (12) (2) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 13 12 2 (by decide))
    have q4 : cell 137 13 (12) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_12_0
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_14_12_2 : cell 137 14 12 2 = true := by
  with_reducible
    have q0 : cell 137 13 (12) (2) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 13 12 2 (by decide))
    have q1 : cell 137 13 (13) (2) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 13 13 2 (by decide))
    have q2 : cell 137 13 (11) (2) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_11_2
    have q3 : cell 137 13 (12) (3) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 13 12 3 (by decide))
    have q4 : cell 137 13 (12) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_12_1
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_14_13_0 : cell 137 14 13 0 = false := by
  with_reducible
    have q0 : cell 137 13 (13) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_13_0
    have q1 : cell 137 13 (14) (0) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 13 14 0 (by decide))
    have q2 : cell 137 13 (12) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_12_0
    have q3 : cell 137 13 (13) (1) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 13 13 1 (by decide))
    have q4 : cell 137 13 (13) (-1) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 13 13 1 (by decide))
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_14_13_1 : cell 137 14 13 1 = false := by
  with_reducible
    have q0 : cell 137 13 (13) (1) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 13 13 1 (by decide))
    have q1 : cell 137 13 (14) (1) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 13 14 1 (by decide))
    have q2 : cell 137 13 (12) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_12_1
    have q3 : cell 137 13 (13) (2) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 13 13 2 (by decide))
    have q4 : cell 137 13 (13) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_13_0
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_14_14_0 : cell 137 14 14 0 = true := by
  with_reducible
    have q0 : cell 137 13 (14) (0) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 13 14 0 (by decide))
    have q1 : cell 137 13 (15) (0) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 13 15 0 (by decide))
    have q2 : cell 137 13 (13) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_13_13_0
    have q3 : cell 137 13 (14) (1) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 13 14 1 (by decide))
    have q4 : cell 137 13 (14) (-1) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 13 14 1 (by decide))
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_15_0_0 : cell 137 15 0 0 = false := by
  with_reducible
    have q0 : cell 137 14 (0) (0) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_0_0
    have q1 : cell 137 14 (1) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_1_0
    have q2 : cell 137 14 (-1) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_1_0
    have q3 : cell 137 14 (0) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_1_0
    have q4 : cell 137 14 (0) (-1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_1_0
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_15_1_0 : cell 137 15 1 0 = false := by
  with_reducible
    have q0 : cell 137 14 (1) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_1_0
    have q1 : cell 137 14 (2) (0) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_2_0
    have q2 : cell 137 14 (0) (0) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_0_0
    have q3 : cell 137 14 (1) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_1_1
    have q4 : cell 137 14 (1) (-1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_1_1
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_15_1_1 : cell 137 15 1 1 = true := by
  with_reducible
    have q0 : cell 137 14 (1) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_1_1
    have q1 : cell 137 14 (2) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_2_1
    have q2 : cell 137 14 (0) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_1_0
    have q3 : cell 137 14 (1) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_2_1
    have q4 : cell 137 14 (1) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_1_0
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_15_2_0 : cell 137 15 2 0 = false := by
  with_reducible
    have q0 : cell 137 14 (2) (0) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_2_0
    have q1 : cell 137 14 (3) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_3_0
    have q2 : cell 137 14 (1) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_1_0
    have q3 : cell 137 14 (2) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_2_1
    have q4 : cell 137 14 (2) (-1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_2_1
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_15_2_1 : cell 137 15 2 1 = false := by
  with_reducible
    have q0 : cell 137 14 (2) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_2_1
    have q1 : cell 137 14 (3) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_3_1
    have q2 : cell 137 14 (1) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_1_1
    have q3 : cell 137 14 (2) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_2_2
    have q4 : cell 137 14 (2) (0) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_2_0
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_15_2_2 : cell 137 15 2 2 = true := by
  with_reducible
    have q0 : cell 137 14 (2) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_2_2
    have q1 : cell 137 14 (3) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_3_2
    have q2 : cell 137 14 (1) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_2_1
    have q3 : cell 137 14 (2) (3) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_3_2
    have q4 : cell 137 14 (2) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_2_1
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_15_3_0 : cell 137 15 3 0 = false := by
  with_reducible
    have q0 : cell 137 14 (3) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_3_0
    have q1 : cell 137 14 (4) (0) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_4_0
    have q2 : cell 137 14 (2) (0) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_2_0
    have q3 : cell 137 14 (3) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_3_1
    have q4 : cell 137 14 (3) (-1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_3_1
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_15_3_1 : cell 137 15 3 1 = true := by
  with_reducible
    have q0 : cell 137 14 (3) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_3_1
    have q1 : cell 137 14 (4) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_4_1
    have q2 : cell 137 14 (2) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_2_1
    have q3 : cell 137 14 (3) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_3_2
    have q4 : cell 137 14 (3) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_3_0
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_15_3_2 : cell 137 15 3 2 = false := by
  with_reducible
    have q0 : cell 137 14 (3) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_3_2
    have q1 : cell 137 14 (4) (2) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_4_2
    have q2 : cell 137 14 (2) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_2_2
    have q3 : cell 137 14 (3) (3) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_3_3
    have q4 : cell 137 14 (3) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_3_1
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_15_3_3 : cell 137 15 3 3 = true := by
  with_reducible
    have q0 : cell 137 14 (3) (3) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_3_3
    have q1 : cell 137 14 (4) (3) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_4_3
    have q2 : cell 137 14 (2) (3) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_3_2
    have q3 : cell 137 14 (3) (4) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_4_3
    have q4 : cell 137 14 (3) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_3_2
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_15_4_0 : cell 137 15 4 0 = false := by
  with_reducible
    have q0 : cell 137 14 (4) (0) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_4_0
    have q1 : cell 137 14 (5) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_5_0
    have q2 : cell 137 14 (3) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_3_0
    have q3 : cell 137 14 (4) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_4_1
    have q4 : cell 137 14 (4) (-1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_4_1
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_15_4_1 : cell 137 15 4 1 = false := by
  with_reducible
    have q0 : cell 137 14 (4) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_4_1
    have q1 : cell 137 14 (5) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_5_1
    have q2 : cell 137 14 (3) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_3_1
    have q3 : cell 137 14 (4) (2) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_4_2
    have q4 : cell 137 14 (4) (0) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_4_0
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_15_4_2 : cell 137 15 4 2 = false := by
  with_reducible
    have q0 : cell 137 14 (4) (2) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_4_2
    have q1 : cell 137 14 (5) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_5_2
    have q2 : cell 137 14 (3) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_3_2
    have q3 : cell 137 14 (4) (3) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_4_3
    have q4 : cell 137 14 (4) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_4_1
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_15_4_3 : cell 137 15 4 3 = false := by
  with_reducible
    have q0 : cell 137 14 (4) (3) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_4_3
    have q1 : cell 137 14 (5) (3) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_5_3
    have q2 : cell 137 14 (3) (3) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_3_3
    have q3 : cell 137 14 (4) (4) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_4_4
    have q4 : cell 137 14 (4) (2) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_4_2
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_15_4_4 : cell 137 15 4 4 = true := by
  with_reducible
    have q0 : cell 137 14 (4) (4) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_4_4
    have q1 : cell 137 14 (5) (4) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_5_4
    have q2 : cell 137 14 (3) (4) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_4_3
    have q3 : cell 137 14 (4) (5) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_5_4
    have q4 : cell 137 14 (4) (3) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_4_3
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_15_5_0 : cell 137 15 5 0 = false := by
  with_reducible
    have q0 : cell 137 14 (5) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_5_0
    have q1 : cell 137 14 (6) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_6_0
    have q2 : cell 137 14 (4) (0) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_4_0
    have q3 : cell 137 14 (5) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_5_1
    have q4 : cell 137 14 (5) (-1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_5_1
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_15_5_1 : cell 137 15 5 1 = true := by
  with_reducible
    have q0 : cell 137 14 (5) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_5_1
    have q1 : cell 137 14 (6) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_6_1
    have q2 : cell 137 14 (4) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_4_1
    have q3 : cell 137 14 (5) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_5_2
    have q4 : cell 137 14 (5) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_5_0
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_15_5_2 : cell 137 15 5 2 = false := by
  with_reducible
    have q0 : cell 137 14 (5) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_5_2
    have q1 : cell 137 14 (6) (2) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_6_2
    have q2 : cell 137 14 (4) (2) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_4_2
    have q3 : cell 137 14 (5) (3) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_5_3
    have q4 : cell 137 14 (5) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_5_1
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_15_5_3 : cell 137 15 5 3 = false := by
  with_reducible
    have q0 : cell 137 14 (5) (3) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_5_3
    have q1 : cell 137 14 (6) (3) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_6_3
    have q2 : cell 137 14 (4) (3) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_4_3
    have q3 : cell 137 14 (5) (4) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_5_4
    have q4 : cell 137 14 (5) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_5_2
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_15_5_4 : cell 137 15 5 4 = false := by
  with_reducible
    have q0 : cell 137 14 (5) (4) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_5_4
    have q1 : cell 137 14 (6) (4) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_6_4
    have q2 : cell 137 14 (4) (4) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_4_4
    have q3 : cell 137 14 (5) (5) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_5_5
    have q4 : cell 137 14 (5) (3) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_5_3
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_15_5_5 : cell 137 15 5 5 = true := by
  with_reducible
    have q0 : cell 137 14 (5) (5) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_5_5
    have q1 : cell 137 14 (6) (5) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_6_5
    have q2 : cell 137 14 (4) (5) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_5_4
    have q3 : cell 137 14 (5) (6) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_6_5
    have q4 : cell 137 14 (5) (4) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_5_4
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_15_6_0 : cell 137 15 6 0 = true := by
  with_reducible
    have q0 : cell 137 14 (6) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_6_0
    have q1 : cell 137 14 (7) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_7_0
    have q2 : cell 137 14 (5) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_5_0
    have q3 : cell 137 14 (6) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_6_1
    have q4 : cell 137 14 (6) (-1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_6_1
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_15_6_1 : cell 137 15 6 1 = false := by
  with_reducible
    have q0 : cell 137 14 (6) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_6_1
    have q1 : cell 137 14 (7) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_7_1
    have q2 : cell 137 14 (5) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_5_1
    have q3 : cell 137 14 (6) (2) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_6_2
    have q4 : cell 137 14 (6) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_6_0
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_15_6_2 : cell 137 15 6 2 = false := by
  with_reducible
    have q0 : cell 137 14 (6) (2) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_6_2
    have q1 : cell 137 14 (7) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_7_2
    have q2 : cell 137 14 (5) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_5_2
    have q3 : cell 137 14 (6) (3) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_6_3
    have q4 : cell 137 14 (6) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_6_1
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_15_6_3 : cell 137 15 6 3 = false := by
  with_reducible
    have q0 : cell 137 14 (6) (3) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_6_3
    have q1 : cell 137 14 (7) (3) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_7_3
    have q2 : cell 137 14 (5) (3) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_5_3
    have q3 : cell 137 14 (6) (4) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_6_4
    have q4 : cell 137 14 (6) (2) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_6_2
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_15_6_4 : cell 137 15 6 4 = true := by
  with_reducible
    have q0 : cell 137 14 (6) (4) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_6_4
    have q1 : cell 137 14 (7) (4) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_7_4
    have q2 : cell 137 14 (5) (4) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_5_4
    have q3 : cell 137 14 (6) (5) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_6_5
    have q4 : cell 137 14 (6) (3) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_6_3
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_15_6_5 : cell 137 15 6 5 = true := by
  with_reducible
    have q0 : cell 137 14 (6) (5) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_6_5
    have q1 : cell 137 14 (7) (5) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_7_5
    have q2 : cell 137 14 (5) (5) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_5_5
    have q3 : cell 137 14 (6) (6) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_6_6
    have q4 : cell 137 14 (6) (4) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_6_4
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_15_6_6 : cell 137 15 6 6 = true := by
  with_reducible
    have q0 : cell 137 14 (6) (6) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_6_6
    have q1 : cell 137 14 (7) (6) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_7_6
    have q2 : cell 137 14 (5) (6) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_6_5
    have q3 : cell 137 14 (6) (7) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_7_6
    have q4 : cell 137 14 (6) (5) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_6_5
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_15_7_0 : cell 137 15 7 0 = true := by
  with_reducible
    have q0 : cell 137 14 (7) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_7_0
    have q1 : cell 137 14 (8) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_8_0
    have q2 : cell 137 14 (6) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_6_0
    have q3 : cell 137 14 (7) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_7_1
    have q4 : cell 137 14 (7) (-1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_7_1
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_15_7_1 : cell 137 15 7 1 = true := by
  with_reducible
    have q0 : cell 137 14 (7) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_7_1
    have q1 : cell 137 14 (8) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_8_1
    have q2 : cell 137 14 (6) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_6_1
    have q3 : cell 137 14 (7) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_7_2
    have q4 : cell 137 14 (7) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_7_0
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_15_7_2 : cell 137 15 7 2 = false := by
  with_reducible
    have q0 : cell 137 14 (7) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_7_2
    have q1 : cell 137 14 (8) (2) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_8_2
    have q2 : cell 137 14 (6) (2) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_6_2
    have q3 : cell 137 14 (7) (3) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_7_3
    have q4 : cell 137 14 (7) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_7_1
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_15_7_3 : cell 137 15 7 3 = true := by
  with_reducible
    have q0 : cell 137 14 (7) (3) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_7_3
    have q1 : cell 137 14 (8) (3) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_8_3
    have q2 : cell 137 14 (6) (3) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_6_3
    have q3 : cell 137 14 (7) (4) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_7_4
    have q4 : cell 137 14 (7) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_7_2
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_15_7_4 : cell 137 15 7 4 = false := by
  with_reducible
    have q0 : cell 137 14 (7) (4) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_7_4
    have q1 : cell 137 14 (8) (4) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_8_4
    have q2 : cell 137 14 (6) (4) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_6_4
    have q3 : cell 137 14 (7) (5) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_7_5
    have q4 : cell 137 14 (7) (3) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_7_3
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_15_7_5 : cell 137 15 7 5 = true := by
  with_reducible
    have q0 : cell 137 14 (7) (5) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_7_5
    have q1 : cell 137 14 (8) (5) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_8_5
    have q2 : cell 137 14 (6) (5) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_6_5
    have q3 : cell 137 14 (7) (6) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_7_6
    have q4 : cell 137 14 (7) (4) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_7_4
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_15_7_6 : cell 137 15 7 6 = false := by
  with_reducible
    have q0 : cell 137 14 (7) (6) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_7_6
    have q1 : cell 137 14 (8) (6) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_8_6
    have q2 : cell 137 14 (6) (6) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_6_6
    have q3 : cell 137 14 (7) (7) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_7_7
    have q4 : cell 137 14 (7) (5) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_7_5
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_15_7_7 : cell 137 15 7 7 = true := by
  with_reducible
    have q0 : cell 137 14 (7) (7) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_7_7
    have q1 : cell 137 14 (8) (7) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 14 8 7 (by decide))
    have q2 : cell 137 14 (6) (7) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_7_6
    have q3 : cell 137 14 (7) (8) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 14 8 7 (by decide))
    have q4 : cell 137 14 (7) (6) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_7_6
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_15_8_0 : cell 137 15 8 0 = true := by
  with_reducible
    have q0 : cell 137 14 (8) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_8_0
    have q1 : cell 137 14 (9) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_9_0
    have q2 : cell 137 14 (7) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_7_0
    have q3 : cell 137 14 (8) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_8_1
    have q4 : cell 137 14 (8) (-1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_8_1
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_15_8_1 : cell 137 15 8 1 = false := by
  with_reducible
    have q0 : cell 137 14 (8) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_8_1
    have q1 : cell 137 14 (9) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_9_1
    have q2 : cell 137 14 (7) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_7_1
    have q3 : cell 137 14 (8) (2) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_8_2
    have q4 : cell 137 14 (8) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_8_0
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_15_8_2 : cell 137 15 8 2 = false := by
  with_reducible
    have q0 : cell 137 14 (8) (2) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_8_2
    have q1 : cell 137 14 (9) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_9_2
    have q2 : cell 137 14 (7) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_7_2
    have q3 : cell 137 14 (8) (3) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_8_3
    have q4 : cell 137 14 (8) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_8_1
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_15_8_3 : cell 137 15 8 3 = false := by
  with_reducible
    have q0 : cell 137 14 (8) (3) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_8_3
    have q1 : cell 137 14 (9) (3) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_9_3
    have q2 : cell 137 14 (7) (3) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_7_3
    have q3 : cell 137 14 (8) (4) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_8_4
    have q4 : cell 137 14 (8) (2) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_8_2
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_15_8_4 : cell 137 15 8 4 = false := by
  with_reducible
    have q0 : cell 137 14 (8) (4) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_8_4
    have q1 : cell 137 14 (9) (4) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_9_4
    have q2 : cell 137 14 (7) (4) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_7_4
    have q3 : cell 137 14 (8) (5) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_8_5
    have q4 : cell 137 14 (8) (3) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_8_3
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_15_8_5 : cell 137 15 8 5 = false := by
  with_reducible
    have q0 : cell 137 14 (8) (5) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_8_5
    have q1 : cell 137 14 (9) (5) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_9_5
    have q2 : cell 137 14 (7) (5) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_7_5
    have q3 : cell 137 14 (8) (6) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_8_6
    have q4 : cell 137 14 (8) (4) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_8_4
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_15_8_6 : cell 137 15 8 6 = false := by
  with_reducible
    have q0 : cell 137 14 (8) (6) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_8_6
    have q1 : cell 137 14 (9) (6) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 14 9 6 (by decide))
    have q2 : cell 137 14 (7) (6) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_7_6
    have q3 : cell 137 14 (8) (7) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 14 8 7 (by decide))
    have q4 : cell 137 14 (8) (5) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_8_5
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_15_8_7 : cell 137 15 8 7 = false := by
  with_reducible
    have q0 : cell 137 14 (8) (7) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 14 8 7 (by decide))
    have q1 : cell 137 14 (9) (7) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 14 9 7 (by decide))
    have q2 : cell 137 14 (7) (7) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_7_7
    have q3 : cell 137 14 (8) (8) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 14 8 8 (by decide))
    have q4 : cell 137 14 (8) (6) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_8_6
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_15_9_0 : cell 137 15 9 0 = false := by
  with_reducible
    have q0 : cell 137 14 (9) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_9_0
    have q1 : cell 137 14 (10) (0) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_10_0
    have q2 : cell 137 14 (8) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_8_0
    have q3 : cell 137 14 (9) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_9_1
    have q4 : cell 137 14 (9) (-1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_9_1
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_15_9_1 : cell 137 15 9 1 = true := by
  with_reducible
    have q0 : cell 137 14 (9) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_9_1
    have q1 : cell 137 14 (10) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_10_1
    have q2 : cell 137 14 (8) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_8_1
    have q3 : cell 137 14 (9) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_9_2
    have q4 : cell 137 14 (9) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_9_0
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_15_9_2 : cell 137 15 9 2 = false := by
  with_reducible
    have q0 : cell 137 14 (9) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_9_2
    have q1 : cell 137 14 (10) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_10_2
    have q2 : cell 137 14 (8) (2) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_8_2
    have q3 : cell 137 14 (9) (3) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_9_3
    have q4 : cell 137 14 (9) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_9_1
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_15_9_3 : cell 137 15 9 3 = false := by
  with_reducible
    have q0 : cell 137 14 (9) (3) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_9_3
    have q1 : cell 137 14 (10) (3) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_10_3
    have q2 : cell 137 14 (8) (3) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_8_3
    have q3 : cell 137 14 (9) (4) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_9_4
    have q4 : cell 137 14 (9) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_9_2
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_15_9_4 : cell 137 15 9 4 = false := by
  with_reducible
    have q0 : cell 137 14 (9) (4) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_9_4
    have q1 : cell 137 14 (10) (4) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_10_4
    have q2 : cell 137 14 (8) (4) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_8_4
    have q3 : cell 137 14 (9) (5) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_9_5
    have q4 : cell 137 14 (9) (3) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_9_3
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_15_9_5 : cell 137 15 9 5 = true := by
  with_reducible
    have q0 : cell 137 14 (9) (5) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_9_5
    have q1 : cell 137 14 (10) (5) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 14 10 5 (by decide))
    have q2 : cell 137 14 (8) (5) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_8_5
    have q3 : cell 137 14 (9) (6) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 14 9 6 (by decide))
    have q4 : cell 137 14 (9) (4) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_9_4
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_15_9_6 : cell 137 15 9 6 = false := by
  with_reducible
    have q0 : cell 137 14 (9) (6) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 14 9 6 (by decide))
    have q1 : cell 137 14 (10) (6) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 14 10 6 (by decide))
    have q2 : cell 137 14 (8) (6) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_8_6
    have q3 : cell 137 14 (9) (7) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 14 9 7 (by decide))
    have q4 : cell 137 14 (9) (5) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_9_5
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_15_10_0 : cell 137 15 10 0 = false := by
  with_reducible
    have q0 : cell 137 14 (10) (0) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_10_0
    have q1 : cell 137 14 (11) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_11_0
    have q2 : cell 137 14 (9) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_9_0
    have q3 : cell 137 14 (10) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_10_1
    have q4 : cell 137 14 (10) (-1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_10_1
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_15_10_1 : cell 137 15 10 1 = false := by
  with_reducible
    have q0 : cell 137 14 (10) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_10_1
    have q1 : cell 137 14 (11) (1) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_11_1
    have q2 : cell 137 14 (9) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_9_1
    have q3 : cell 137 14 (10) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_10_2
    have q4 : cell 137 14 (10) (0) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_10_0
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_15_10_2 : cell 137 15 10 2 = true := by
  with_reducible
    have q0 : cell 137 14 (10) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_10_2
    have q1 : cell 137 14 (11) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_11_2
    have q2 : cell 137 14 (9) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_9_2
    have q3 : cell 137 14 (10) (3) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_10_3
    have q4 : cell 137 14 (10) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_10_1
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_15_10_3 : cell 137 15 10 3 = false := by
  with_reducible
    have q0 : cell 137 14 (10) (3) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_10_3
    have q1 : cell 137 14 (11) (3) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_11_3
    have q2 : cell 137 14 (9) (3) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_9_3
    have q3 : cell 137 14 (10) (4) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_10_4
    have q4 : cell 137 14 (10) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_10_2
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_15_10_4 : cell 137 15 10 4 = false := by
  with_reducible
    have q0 : cell 137 14 (10) (4) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_10_4
    have q1 : cell 137 14 (11) (4) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 14 11 4 (by decide))
    have q2 : cell 137 14 (9) (4) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_9_4
    have q3 : cell 137 14 (10) (5) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 14 10 5 (by decide))
    have q4 : cell 137 14 (10) (3) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_10_3
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_15_10_5 : cell 137 15 10 5 = false := by
  with_reducible
    have q0 : cell 137 14 (10) (5) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 14 10 5 (by decide))
    have q1 : cell 137 14 (11) (5) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 14 11 5 (by decide))
    have q2 : cell 137 14 (9) (5) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_9_5
    have q3 : cell 137 14 (10) (6) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 14 10 6 (by decide))
    have q4 : cell 137 14 (10) (4) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_10_4
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_15_11_0 : cell 137 15 11 0 = false := by
  with_reducible
    have q0 : cell 137 14 (11) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_11_0
    have q1 : cell 137 14 (12) (0) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_12_0
    have q2 : cell 137 14 (10) (0) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_10_0
    have q3 : cell 137 14 (11) (1) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_11_1
    have q4 : cell 137 14 (11) (-1) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_11_1
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_15_11_1 : cell 137 15 11 1 = false := by
  with_reducible
    have q0 : cell 137 14 (11) (1) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_11_1
    have q1 : cell 137 14 (12) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_12_1
    have q2 : cell 137 14 (10) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_10_1
    have q3 : cell 137 14 (11) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_11_2
    have q4 : cell 137 14 (11) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_11_0
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_15_11_2 : cell 137 15 11 2 = false := by
  with_reducible
    have q0 : cell 137 14 (11) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_11_2
    have q1 : cell 137 14 (12) (2) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_12_2
    have q2 : cell 137 14 (10) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_10_2
    have q3 : cell 137 14 (11) (3) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_11_3
    have q4 : cell 137 14 (11) (1) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_11_1
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_15_11_3 : cell 137 15 11 3 = true := by
  with_reducible
    have q0 : cell 137 14 (11) (3) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_11_3
    have q1 : cell 137 14 (12) (3) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 14 12 3 (by decide))
    have q2 : cell 137 14 (10) (3) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_10_3
    have q3 : cell 137 14 (11) (4) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 14 11 4 (by decide))
    have q4 : cell 137 14 (11) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_11_2
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_15_11_4 : cell 137 15 11 4 = false := by
  with_reducible
    have q0 : cell 137 14 (11) (4) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 14 11 4 (by decide))
    have q1 : cell 137 14 (12) (4) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 14 12 4 (by decide))
    have q2 : cell 137 14 (10) (4) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_10_4
    have q3 : cell 137 14 (11) (5) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 14 11 5 (by decide))
    have q4 : cell 137 14 (11) (3) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_11_3
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_15_12_0 : cell 137 15 12 0 = false := by
  with_reducible
    have q0 : cell 137 14 (12) (0) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_12_0
    have q1 : cell 137 14 (13) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_13_0
    have q2 : cell 137 14 (11) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_11_0
    have q3 : cell 137 14 (12) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_12_1
    have q4 : cell 137 14 (12) (-1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_12_1
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_15_12_1 : cell 137 15 12 1 = false := by
  with_reducible
    have q0 : cell 137 14 (12) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_12_1
    have q1 : cell 137 14 (13) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_13_1
    have q2 : cell 137 14 (11) (1) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_11_1
    have q3 : cell 137 14 (12) (2) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_12_2
    have q4 : cell 137 14 (12) (0) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_12_0
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_15_12_2 : cell 137 15 12 2 = false := by
  with_reducible
    have q0 : cell 137 14 (12) (2) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_12_2
    have q1 : cell 137 14 (13) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 14 13 2 (by decide))
    have q2 : cell 137 14 (11) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_11_2
    have q3 : cell 137 14 (12) (3) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 14 12 3 (by decide))
    have q4 : cell 137 14 (12) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_12_1
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_15_12_3 : cell 137 15 12 3 = false := by
  with_reducible
    have q0 : cell 137 14 (12) (3) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 14 12 3 (by decide))
    have q1 : cell 137 14 (13) (3) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 14 13 3 (by decide))
    have q2 : cell 137 14 (11) (3) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_11_3
    have q3 : cell 137 14 (12) (4) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 14 12 4 (by decide))
    have q4 : cell 137 14 (12) (2) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_12_2
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_15_13_0 : cell 137 15 13 0 = false := by
  with_reducible
    have q0 : cell 137 14 (13) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_13_0
    have q1 : cell 137 14 (14) (0) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_14_0
    have q2 : cell 137 14 (12) (0) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_12_0
    have q3 : cell 137 14 (13) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_13_1
    have q4 : cell 137 14 (13) (-1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_13_1
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_15_13_1 : cell 137 15 13 1 = true := by
  with_reducible
    have q0 : cell 137 14 (13) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_13_1
    have q1 : cell 137 14 (14) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 14 14 1 (by decide))
    have q2 : cell 137 14 (12) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_12_1
    have q3 : cell 137 14 (13) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 14 13 2 (by decide))
    have q4 : cell 137 14 (13) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_13_0
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_15_13_2 : cell 137 15 13 2 = false := by
  with_reducible
    have q0 : cell 137 14 (13) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 14 13 2 (by decide))
    have q1 : cell 137 14 (14) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 14 14 2 (by decide))
    have q2 : cell 137 14 (12) (2) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_12_2
    have q3 : cell 137 14 (13) (3) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 14 13 3 (by decide))
    have q4 : cell 137 14 (13) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_13_1
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_15_14_0 : cell 137 15 14 0 = false := by
  with_reducible
    have q0 : cell 137 14 (14) (0) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_14_0
    have q1 : cell 137 14 (15) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 14 15 0 (by decide))
    have q2 : cell 137 14 (13) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_13_0
    have q3 : cell 137 14 (14) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 14 14 1 (by decide))
    have q4 : cell 137 14 (14) (-1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 14 14 1 (by decide))
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_15_14_1 : cell 137 15 14 1 = false := by
  with_reducible
    have q0 : cell 137 14 (14) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 14 14 1 (by decide))
    have q1 : cell 137 14 (15) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 14 15 1 (by decide))
    have q2 : cell 137 14 (13) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_13_1
    have q3 : cell 137 14 (14) (2) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 14 14 2 (by decide))
    have q4 : cell 137 14 (14) (0) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_14_0
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma value_15_15_0 : cell 137 15 15 0 = false := by
  with_reducible
    have q0 : cell 137 14 (15) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 14 15 0 (by decide))
    have q1 : cell 137 14 (16) (0) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 14 16 0 (by decide))
    have q2 : cell 137 14 (14) (0) = true := by
      rw [canonical]
      norm_num [max_def, min_def]
      exact value_14_14_0
    have q3 : cell 137 14 (15) (1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 14 15 1 (by decide))
    have q4 : cell 137 14 (15) (-1) = false := by
      rw [canonical]
      norm_num [max_def, min_def]
      simpa using (outside 14 15 1 (by decide))
    rw [cell]
    norm_num only
    simp only [q0, q1, q2, q3, q4]
    decide
private lemma initial_0 : a 0 = 1 := by
  simp only [a, Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num only
  norm_num [value_0_0_0]
private lemma initial_1 : a 1 = 0 := by
  simp only [a, Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num only
  rw [show cell 137 1 (-1) 0 = cell 137 1 1 0 from reflect_x 137 1 1 0]
  norm_num [value_1_0_0, value_1_1_0]
private lemma initial_2 : a 2 = 5 := by
  simp only [a, Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num only
  rw [show cell 137 2 (-2) 0 = cell 137 2 2 0 from reflect_x 137 2 2 0]
  rw [show cell 137 2 (-1) 0 = cell 137 2 1 0 from reflect_x 137 2 1 0]
  norm_num [value_2_0_0, value_2_1_0, value_2_2_0]
private lemma initial_3 : a 3 = 0 := by
  simp only [a, Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num only
  rw [show cell 137 3 (-3) 0 = cell 137 3 3 0 from reflect_x 137 3 3 0]
  rw [show cell 137 3 (-2) 0 = cell 137 3 2 0 from reflect_x 137 3 2 0]
  rw [show cell 137 3 (-1) 0 = cell 137 3 1 0 from reflect_x 137 3 1 0]
  norm_num [value_3_0_0, value_3_1_0, value_3_2_0, value_3_3_0]
private lemma initial_4 : a 4 = 21 := by
  simp only [a, Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num only
  rw [show cell 137 4 (-4) 0 = cell 137 4 4 0 from reflect_x 137 4 4 0]
  rw [show cell 137 4 (-3) 0 = cell 137 4 3 0 from reflect_x 137 4 3 0]
  rw [show cell 137 4 (-2) 0 = cell 137 4 2 0 from reflect_x 137 4 2 0]
  rw [show cell 137 4 (-1) 0 = cell 137 4 1 0 from reflect_x 137 4 1 0]
  norm_num [value_4_0_0, value_4_1_0, value_4_2_0, value_4_3_0, value_4_4_0]
private lemma initial_5 : a 5 = 0 := by
  simp only [a, Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num only
  rw [show cell 137 5 (-5) 0 = cell 137 5 5 0 from reflect_x 137 5 5 0]
  rw [show cell 137 5 (-4) 0 = cell 137 5 4 0 from reflect_x 137 5 4 0]
  rw [show cell 137 5 (-3) 0 = cell 137 5 3 0 from reflect_x 137 5 3 0]
  rw [show cell 137 5 (-2) 0 = cell 137 5 2 0 from reflect_x 137 5 2 0]
  rw [show cell 137 5 (-1) 0 = cell 137 5 1 0 from reflect_x 137 5 1 0]
  norm_num [value_5_0_0, value_5_1_0, value_5_2_0, value_5_3_0, value_5_4_0, value_5_5_0]
private lemma initial_6 : a 6 = 85 := by
  simp only [a, Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num only
  rw [show cell 137 6 (-6) 0 = cell 137 6 6 0 from reflect_x 137 6 6 0]
  rw [show cell 137 6 (-5) 0 = cell 137 6 5 0 from reflect_x 137 6 5 0]
  rw [show cell 137 6 (-4) 0 = cell 137 6 4 0 from reflect_x 137 6 4 0]
  rw [show cell 137 6 (-3) 0 = cell 137 6 3 0 from reflect_x 137 6 3 0]
  rw [show cell 137 6 (-2) 0 = cell 137 6 2 0 from reflect_x 137 6 2 0]
  rw [show cell 137 6 (-1) 0 = cell 137 6 1 0 from reflect_x 137 6 1 0]
  norm_num [value_6_0_0, value_6_1_0, value_6_2_0, value_6_3_0, value_6_4_0, value_6_5_0, value_6_6_0]
private lemma initial_7 : a 7 = 0 := by
  simp only [a, Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num only
  rw [show cell 137 7 (-7) 0 = cell 137 7 7 0 from reflect_x 137 7 7 0]
  rw [show cell 137 7 (-6) 0 = cell 137 7 6 0 from reflect_x 137 7 6 0]
  rw [show cell 137 7 (-5) 0 = cell 137 7 5 0 from reflect_x 137 7 5 0]
  rw [show cell 137 7 (-4) 0 = cell 137 7 4 0 from reflect_x 137 7 4 0]
  rw [show cell 137 7 (-3) 0 = cell 137 7 3 0 from reflect_x 137 7 3 0]
  rw [show cell 137 7 (-2) 0 = cell 137 7 2 0 from reflect_x 137 7 2 0]
  rw [show cell 137 7 (-1) 0 = cell 137 7 1 0 from reflect_x 137 7 1 0]
  norm_num [value_7_0_0, value_7_1_0, value_7_2_0, value_7_3_0, value_7_4_0, value_7_5_0, value_7_6_0, value_7_7_0]
private lemma initial_8 : a 8 = 349 := by
  simp only [a, Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num only
  rw [show cell 137 8 (-8) 0 = cell 137 8 8 0 from reflect_x 137 8 8 0]
  rw [show cell 137 8 (-7) 0 = cell 137 8 7 0 from reflect_x 137 8 7 0]
  rw [show cell 137 8 (-6) 0 = cell 137 8 6 0 from reflect_x 137 8 6 0]
  rw [show cell 137 8 (-5) 0 = cell 137 8 5 0 from reflect_x 137 8 5 0]
  rw [show cell 137 8 (-4) 0 = cell 137 8 4 0 from reflect_x 137 8 4 0]
  rw [show cell 137 8 (-3) 0 = cell 137 8 3 0 from reflect_x 137 8 3 0]
  rw [show cell 137 8 (-2) 0 = cell 137 8 2 0 from reflect_x 137 8 2 0]
  rw [show cell 137 8 (-1) 0 = cell 137 8 1 0 from reflect_x 137 8 1 0]
  norm_num [value_8_0_0, value_8_1_0, value_8_2_0, value_8_3_0, value_8_4_0, value_8_5_0, value_8_6_0, value_8_7_0, value_8_8_0]
private lemma initial_9 : a 9 = 20 := by
  simp only [a, Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num only
  rw [show cell 137 9 (-9) 0 = cell 137 9 9 0 from reflect_x 137 9 9 0]
  rw [show cell 137 9 (-8) 0 = cell 137 9 8 0 from reflect_x 137 9 8 0]
  rw [show cell 137 9 (-7) 0 = cell 137 9 7 0 from reflect_x 137 9 7 0]
  rw [show cell 137 9 (-6) 0 = cell 137 9 6 0 from reflect_x 137 9 6 0]
  rw [show cell 137 9 (-5) 0 = cell 137 9 5 0 from reflect_x 137 9 5 0]
  rw [show cell 137 9 (-4) 0 = cell 137 9 4 0 from reflect_x 137 9 4 0]
  rw [show cell 137 9 (-3) 0 = cell 137 9 3 0 from reflect_x 137 9 3 0]
  rw [show cell 137 9 (-2) 0 = cell 137 9 2 0 from reflect_x 137 9 2 0]
  rw [show cell 137 9 (-1) 0 = cell 137 9 1 0 from reflect_x 137 9 1 0]
  norm_num [value_9_0_0, value_9_1_0, value_9_2_0, value_9_3_0, value_9_4_0, value_9_5_0, value_9_6_0, value_9_7_0, value_9_8_0, value_9_9_0]
private lemma initial_10 : a 10 = 1345 := by
  simp only [a, Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num only
  rw [show cell 137 10 (-10) 0 = cell 137 10 10 0 from reflect_x 137 10 10 0]
  rw [show cell 137 10 (-9) 0 = cell 137 10 9 0 from reflect_x 137 10 9 0]
  rw [show cell 137 10 (-8) 0 = cell 137 10 8 0 from reflect_x 137 10 8 0]
  rw [show cell 137 10 (-7) 0 = cell 137 10 7 0 from reflect_x 137 10 7 0]
  rw [show cell 137 10 (-6) 0 = cell 137 10 6 0 from reflect_x 137 10 6 0]
  rw [show cell 137 10 (-5) 0 = cell 137 10 5 0 from reflect_x 137 10 5 0]
  rw [show cell 137 10 (-4) 0 = cell 137 10 4 0 from reflect_x 137 10 4 0]
  rw [show cell 137 10 (-3) 0 = cell 137 10 3 0 from reflect_x 137 10 3 0]
  rw [show cell 137 10 (-2) 0 = cell 137 10 2 0 from reflect_x 137 10 2 0]
  rw [show cell 137 10 (-1) 0 = cell 137 10 1 0 from reflect_x 137 10 1 0]
  norm_num [value_10_0_0, value_10_1_0, value_10_2_0, value_10_3_0, value_10_4_0, value_10_5_0, value_10_6_0, value_10_7_0, value_10_8_0, value_10_9_0, value_10_10_0]
private lemma initial_11 : a 11 = 28 := by
  simp only [a, Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num only
  rw [show cell 137 11 (-11) 0 = cell 137 11 11 0 from reflect_x 137 11 11 0]
  rw [show cell 137 11 (-10) 0 = cell 137 11 10 0 from reflect_x 137 11 10 0]
  rw [show cell 137 11 (-9) 0 = cell 137 11 9 0 from reflect_x 137 11 9 0]
  rw [show cell 137 11 (-8) 0 = cell 137 11 8 0 from reflect_x 137 11 8 0]
  rw [show cell 137 11 (-7) 0 = cell 137 11 7 0 from reflect_x 137 11 7 0]
  rw [show cell 137 11 (-6) 0 = cell 137 11 6 0 from reflect_x 137 11 6 0]
  rw [show cell 137 11 (-5) 0 = cell 137 11 5 0 from reflect_x 137 11 5 0]
  rw [show cell 137 11 (-4) 0 = cell 137 11 4 0 from reflect_x 137 11 4 0]
  rw [show cell 137 11 (-3) 0 = cell 137 11 3 0 from reflect_x 137 11 3 0]
  rw [show cell 137 11 (-2) 0 = cell 137 11 2 0 from reflect_x 137 11 2 0]
  rw [show cell 137 11 (-1) 0 = cell 137 11 1 0 from reflect_x 137 11 1 0]
  norm_num [value_11_0_0, value_11_1_0, value_11_2_0, value_11_3_0, value_11_4_0, value_11_5_0, value_11_6_0, value_11_7_0, value_11_8_0, value_11_9_0, value_11_10_0, value_11_11_0]
private lemma initial_12 : a 12 = 5589 := by
  simp only [a, Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num only
  rw [show cell 137 12 (-12) 0 = cell 137 12 12 0 from reflect_x 137 12 12 0]
  rw [show cell 137 12 (-11) 0 = cell 137 12 11 0 from reflect_x 137 12 11 0]
  rw [show cell 137 12 (-10) 0 = cell 137 12 10 0 from reflect_x 137 12 10 0]
  rw [show cell 137 12 (-9) 0 = cell 137 12 9 0 from reflect_x 137 12 9 0]
  rw [show cell 137 12 (-8) 0 = cell 137 12 8 0 from reflect_x 137 12 8 0]
  rw [show cell 137 12 (-7) 0 = cell 137 12 7 0 from reflect_x 137 12 7 0]
  rw [show cell 137 12 (-6) 0 = cell 137 12 6 0 from reflect_x 137 12 6 0]
  rw [show cell 137 12 (-5) 0 = cell 137 12 5 0 from reflect_x 137 12 5 0]
  rw [show cell 137 12 (-4) 0 = cell 137 12 4 0 from reflect_x 137 12 4 0]
  rw [show cell 137 12 (-3) 0 = cell 137 12 3 0 from reflect_x 137 12 3 0]
  rw [show cell 137 12 (-2) 0 = cell 137 12 2 0 from reflect_x 137 12 2 0]
  rw [show cell 137 12 (-1) 0 = cell 137 12 1 0 from reflect_x 137 12 1 0]
  norm_num [value_12_0_0, value_12_1_0, value_12_2_0, value_12_3_0, value_12_4_0, value_12_5_0, value_12_6_0, value_12_7_0, value_12_8_0, value_12_9_0, value_12_10_0, value_12_11_0, value_12_12_0]
private lemma initial_13 : a 13 = 320 := by
  simp only [a, Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num only
  rw [show cell 137 13 (-13) 0 = cell 137 13 13 0 from reflect_x 137 13 13 0]
  rw [show cell 137 13 (-12) 0 = cell 137 13 12 0 from reflect_x 137 13 12 0]
  rw [show cell 137 13 (-11) 0 = cell 137 13 11 0 from reflect_x 137 13 11 0]
  rw [show cell 137 13 (-10) 0 = cell 137 13 10 0 from reflect_x 137 13 10 0]
  rw [show cell 137 13 (-9) 0 = cell 137 13 9 0 from reflect_x 137 13 9 0]
  rw [show cell 137 13 (-8) 0 = cell 137 13 8 0 from reflect_x 137 13 8 0]
  rw [show cell 137 13 (-7) 0 = cell 137 13 7 0 from reflect_x 137 13 7 0]
  rw [show cell 137 13 (-6) 0 = cell 137 13 6 0 from reflect_x 137 13 6 0]
  rw [show cell 137 13 (-5) 0 = cell 137 13 5 0 from reflect_x 137 13 5 0]
  rw [show cell 137 13 (-4) 0 = cell 137 13 4 0 from reflect_x 137 13 4 0]
  rw [show cell 137 13 (-3) 0 = cell 137 13 3 0 from reflect_x 137 13 3 0]
  rw [show cell 137 13 (-2) 0 = cell 137 13 2 0 from reflect_x 137 13 2 0]
  rw [show cell 137 13 (-1) 0 = cell 137 13 1 0 from reflect_x 137 13 1 0]
  norm_num [value_13_0_0, value_13_1_0, value_13_2_0, value_13_3_0, value_13_4_0, value_13_5_0, value_13_6_0, value_13_7_0, value_13_8_0, value_13_9_0, value_13_10_0, value_13_11_0, value_13_12_0, value_13_13_0]
private lemma initial_14 : a 14 = 21525 := by
  simp only [a, Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num only
  rw [show cell 137 14 (-14) 0 = cell 137 14 14 0 from reflect_x 137 14 14 0]
  rw [show cell 137 14 (-13) 0 = cell 137 14 13 0 from reflect_x 137 14 13 0]
  rw [show cell 137 14 (-12) 0 = cell 137 14 12 0 from reflect_x 137 14 12 0]
  rw [show cell 137 14 (-11) 0 = cell 137 14 11 0 from reflect_x 137 14 11 0]
  rw [show cell 137 14 (-10) 0 = cell 137 14 10 0 from reflect_x 137 14 10 0]
  rw [show cell 137 14 (-9) 0 = cell 137 14 9 0 from reflect_x 137 14 9 0]
  rw [show cell 137 14 (-8) 0 = cell 137 14 8 0 from reflect_x 137 14 8 0]
  rw [show cell 137 14 (-7) 0 = cell 137 14 7 0 from reflect_x 137 14 7 0]
  rw [show cell 137 14 (-6) 0 = cell 137 14 6 0 from reflect_x 137 14 6 0]
  rw [show cell 137 14 (-5) 0 = cell 137 14 5 0 from reflect_x 137 14 5 0]
  rw [show cell 137 14 (-4) 0 = cell 137 14 4 0 from reflect_x 137 14 4 0]
  rw [show cell 137 14 (-3) 0 = cell 137 14 3 0 from reflect_x 137 14 3 0]
  rw [show cell 137 14 (-2) 0 = cell 137 14 2 0 from reflect_x 137 14 2 0]
  rw [show cell 137 14 (-1) 0 = cell 137 14 1 0 from reflect_x 137 14 1 0]
  norm_num [value_14_0_0, value_14_1_0, value_14_2_0, value_14_3_0, value_14_4_0, value_14_5_0, value_14_6_0, value_14_7_0, value_14_8_0, value_14_9_0, value_14_10_0, value_14_11_0, value_14_12_0, value_14_13_0, value_14_14_0]
private lemma initial_15 : a 15 = 448 := by
  simp only [a, Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num only
  rw [show cell 137 15 (-15) 0 = cell 137 15 15 0 from reflect_x 137 15 15 0]
  rw [show cell 137 15 (-14) 0 = cell 137 15 14 0 from reflect_x 137 15 14 0]
  rw [show cell 137 15 (-13) 0 = cell 137 15 13 0 from reflect_x 137 15 13 0]
  rw [show cell 137 15 (-12) 0 = cell 137 15 12 0 from reflect_x 137 15 12 0]
  rw [show cell 137 15 (-11) 0 = cell 137 15 11 0 from reflect_x 137 15 11 0]
  rw [show cell 137 15 (-10) 0 = cell 137 15 10 0 from reflect_x 137 15 10 0]
  rw [show cell 137 15 (-9) 0 = cell 137 15 9 0 from reflect_x 137 15 9 0]
  rw [show cell 137 15 (-8) 0 = cell 137 15 8 0 from reflect_x 137 15 8 0]
  rw [show cell 137 15 (-7) 0 = cell 137 15 7 0 from reflect_x 137 15 7 0]
  rw [show cell 137 15 (-6) 0 = cell 137 15 6 0 from reflect_x 137 15 6 0]
  rw [show cell 137 15 (-5) 0 = cell 137 15 5 0 from reflect_x 137 15 5 0]
  rw [show cell 137 15 (-4) 0 = cell 137 15 4 0 from reflect_x 137 15 4 0]
  rw [show cell 137 15 (-3) 0 = cell 137 15 3 0 from reflect_x 137 15 3 0]
  rw [show cell 137 15 (-2) 0 = cell 137 15 2 0 from reflect_x 137 15 2 0]
  rw [show cell 137 15 (-1) 0 = cell 137 15 1 0 from reflect_x 137 15 1 0]
  norm_num [value_15_0_0, value_15_1_0, value_15_2_0, value_15_3_0, value_15_4_0, value_15_5_0, value_15_6_0, value_15_7_0, value_15_8_0, value_15_9_0, value_15_10_0, value_15_11_0, value_15_12_0, value_15_13_0, value_15_14_0, value_15_15_0]
lemma initial : ∀ n : ℕ, n < 16 → (a n : ℚ) = (if n = 0 then 1 else   if n = 1 then 0 else   if n = 2 then 5 else   if n = 3 then 0 else   if n = 4 then 21 else   if n = 5 then 0 else   if n = 6 then 85 else   if n = 7 then 0 else   if n = 8 then 349 else   if n = 9 then 20 else   if n = 10 then 1345 else   if n = 11 then 28 else   if n = 12 then 5589 else   if n = 13 then 320 else   if n = 14 then 21525 else   if n = 15 then 448 else   0 : ℚ) := by
  intro n hn
  interval_cases n <;> norm_num [initial_0, initial_1, initial_2, initial_3, initial_4, initial_5, initial_6, initial_7, initial_8, initial_9, initial_10, initial_11, initial_12, initial_13, initial_14, initial_15]
end OMA.R_oeis_a279143_R1.Certificate

open OMA.S_oeis_a279143 PowerSeries
namespace OMA.R_oeis_a279143_R1

def H1 : Prop := ∀ n : ℕ, (a (n+12) : ℚ) = 256*a (n+4) + (if n % 6 = 0 then 213 else   if n % 6 = 1 then 320 else   if n % 6 = 2 then -235 else   if n % 6 = 3 then 448 else   if n % 6 = 4 then 85 else   0 : ℚ)

def H2 : Prop := ∀ f : ℕ → ℚ, (∀ n : ℕ, n < 16 → f n = (if n = 0 then 1 else   if n = 1 then 0 else   if n = 2 then 5 else   if n = 3 then 0 else   if n = 4 then 21 else   if n = 5 then 0 else   if n = 6 then 85 else   if n = 7 then 0 else   if n = 8 then 349 else   if n = 9 then 20 else   if n = 10 then 1345 else   if n = 11 then 28 else   if n = 12 then 5589 else   if n = 13 then 320 else   if n = 14 then 21525 else   if n = 15 then 448 else   0 : ℚ)) → (∀ n : ℕ, f (n+12) = 256*f (n+4) + (if n % 6 = 0 then 213 else   if n % 6 = 1 then 320 else   if n % 6 = 2 then -235 else   if n % 6 = 3 then 448 else   if n % 6 = 4 then 85 else   0 : ℚ)) → (∀ n : ℕ, 16 ≤ n → f n = -f (n - 1) + f (n - 3) + f (n - 4) + 256 * f (n - 8) + 256 * f (n - 9) - 256 * f (n - 11) - 256 * f (n - 12)) ∧ (PowerSeries.mk f * (256 * X ^ 12 + 256 * X ^ 11 - 256 * X ^ 9 - 256 * X ^ 8 - X ^ 4 - X ^ 3 + X + 1 : PowerSeries ℚ) = -28 * X ^ 15 - 8 * X ^ 14 + 448 * X ^ 13 + 128 * X ^ 12 + 28 * X ^ 9 + 72 * X ^ 8 + 64 * X ^ 7 + 80 * X ^ 6 + 16 * X ^ 5 + 20 * X ^ 4 + 4 * X ^ 3 + 5 * X ^ 2 + X + 1)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a279143.main := by
  intro h1 h2
  exact h2 (fun n => (a n : ℚ)) OMA.R_oeis_a279143_R1.Certificate.initial h1

end OMA.R_oeis_a279143_R1
