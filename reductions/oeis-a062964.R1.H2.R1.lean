import OMAReductions.R_oeis_a062964_R1

/-!
# A tail estimate and a digit-separation bound for the hexadecimal recurrence

Write `c m` for the rational correction in the recurrence for `x m`. For `m ≥ 2`,
clearing denominators gives `0 < c m < 15 / (64 * (m - 1)^2)`. Thus the total
increment beyond `16 * x n`, in units of the digit at `n`, is strictly less
than `1 / (4 * n^2)` by the geometric series with ratio `1 / 16`.

H1 asks for a finite upper endpoint witnessing this estimate. H2 places the
upper bound at or below the next integer. Together they give the certificate
required by the parent reduction.
-/

namespace OMA.R_oeis_a062964_R1_H2_R1
open OMA.S_oeis_a062964

/-- A finite upper endpoint lies below the uniform bound on the tail. -/
def H1 : Prop := ∀ n : ℕ, 1 ≤ n → ∃ k : ℕ, n ≤ k ∧
  16 * (x k + 1/15) / 16^k < (16 * x n + 1 / (4 * (n : ℚ)^2)) / 16^n

/-- The next integer lies at least a quarter inverse square above `16 * x n`. -/
def H2 : Prop := ∀ n : ℕ, 1 ≤ n →
  16 * x n + 1 / (4 * (n : ℚ)^2) ≤ (⌊16 * x n⌋ : ℚ) + 1

theorem main : H1 → H2 → OMA.R_oeis_a062964_R1.H2 := by
  intro tail gap n hn
  obtain ⟨k, hnk, upper⟩ := tail n hn
  have denominator : 0 ≤ (16 : ℚ)^n := pow_nonneg (by decide) n
  exact ⟨k, hnk, lt_of_lt_of_le upper (div_le_div_of_nonneg_right (gap n hn) denominator)⟩

end OMA.R_oeis_a062964_R1_H2_R1
