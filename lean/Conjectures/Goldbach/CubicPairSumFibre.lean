import Mathlib

/-!
Standalone tool module: pair-sum fibres of a cubic integer polynomial.

This module is task agnostic and depends only on Mathlib. For a cubic

  P (X) = c3 X^3 + c2 X^2 + c1 X + c0

and integers x, y with s = x + y and p = x * y one has

  P x + P y = fsum s - p * gsum s,   where
  fsum s = c3 s^3 + c2 s^2 + c1 s + 2 c0,   gsum s = 3 c3 s + 2 c2.

Clearing the denominators of gsum shows that gsum divides a fixed integer that depends
only on the value t of P x + P y and on the coefficients:

  gsum (x + y)  divides  27 c3^2 t - residue,   residue = 4 c2^3 - 18 c1 c3 c2 + 54 c0 c3^2.

Hence every fibre of the map (x, y) |-> P x + P y is controlled by a divisor count, and
the single degenerate value gsum = 0 is handled by the growth bound on P.

Main theorem: `Conjectures.Goldbach.CubicPairSumFibre`, stating the divisibility for an
arbitrary representation of t. Reusable helpers live in
`Conjectures.Goldbach.CubicPairSumFibre_aux`.

Community dependencies: none (Mathlib only).
-/

namespace Conjectures.Goldbach.CubicPairSumFibre_aux

open Finset

/-- Coefficients of the cubic polynomial, expanded over four monomials. -/
theorem eval_cubic (P : Polynomial ℤ) (h3 : P.natDegree = 3) (x : ℤ) :
    P.eval x = P.coeff 0 + P.coeff 1 * x + P.coeff 2 * x ^ 2 + P.coeff 3 * x ^ 3 := by
  have hlt : P.natDegree < 4 := by omega
  rw [Polynomial.eval_eq_sum_range' (p := P) hlt x]
  simp [Finset.sum_range_succ]

/-- The symmetric part of the pair sum, written in the sum `s = x + y`. -/
def fsum (c0 c1 c2 c3 s : ℤ) : ℤ := c3 * s ^ 3 + c2 * s ^ 2 + c1 * s + 2 * c0

/-- The coefficient of the product `x * y` in the pair sum. -/
def gsum (c2 c3 s : ℤ) : ℤ := 3 * c3 * s + 2 * c2

/-- The pair sum of a cubic at two integers, split into sum and product parts. -/
theorem pair_sum_identity (c0 c1 c2 c3 x y : ℤ) :
    (c0 + c1 * x + c2 * x ^ 2 + c3 * x ^ 3) + (c0 + c1 * y + c2 * y ^ 2 + c3 * y ^ 3) =
      fsum c0 c1 c2 c3 (x + y) - x * y * gsum c2 c3 (x + y) := by
  simp only [fsum, gsum]
  ring

/-- The fixed remainder left by `27 * c3 ^ 2 * fsum` modulo `gsum`. -/
def residue (c0 c1 c2 c3 : ℤ) : ℤ :=
  4 * c2 ^ 3 - 18 * c1 * c3 * c2 + 54 * c0 * c3 ^ 2

/-- Division identity for `27 * c3 ^ 2 * fsum`. -/
theorem residue_identity (c0 c1 c2 c3 s : ℤ) :
    27 * c3 ^ 2 * fsum c0 c1 c2 c3 s - residue c0 c1 c2 c3 =
      gsum c2 c3 s * (gsum c2 c3 s ^ 2 - 3 * c2 * gsum c2 c3 s + 9 * c1 * c3) := by
  simp only [fsum, gsum, residue]
  ring

/-- Divisibility by the linear factor forces the value to be the fixed residue value. -/
theorem residue_of_divisibility (c0 c1 c2 c3 s t : ℤ)
    (h : gsum c2 c3 s ∣ fsum c0 c1 c2 c3 s - t) :
    gsum c2 c3 s ∣ 27 * c3 ^ 2 * t - residue c0 c1 c2 c3 := by
  obtain ⟨k, hk⟩ := h
  refine ⟨(gsum c2 c3 s ^ 2 - 3 * c2 * gsum c2 c3 s + 9 * c1 * c3) - 27 * c3 ^ 2 * k, ?_⟩
  have ht : t = fsum c0 c1 c2 c3 s - gsum c2 c3 s * k := by linarith [hk]
  have hR : residue c0 c1 c2 c3 = 27 * c3 ^ 2 * fsum c0 c1 c2 c3 s -
      gsum c2 c3 s * (gsum c2 c3 s ^ 2 - 3 * c2 * gsum c2 c3 s + 9 * c1 * c3) := by
    linarith [residue_identity c0 c1 c2 c3 s]
  rw [ht, hR]
  ring

/-- Uniform magnitude bound for a cubic on the initial segment. -/
theorem eval_magnitude (P : Polynomial ℤ) (h3 : P.natDegree = 3) {M x : ℕ} (hM : 1 ≤ M)
    (hx : x ≤ M) :
    |(((P.eval (x : ℤ) : ℤ)) : ℝ)| ≤
      (|((P.coeff 0 : ℤ) : ℝ)| + |((P.coeff 1 : ℤ) : ℝ)| + |((P.coeff 2 : ℤ) : ℝ)| +
        |((P.coeff 3 : ℤ) : ℝ)|) * (M : ℝ) ^ 3 := by
  have hxR : (0 : ℝ) ≤ (x : ℝ) := by positivity
  have hxM : (x : ℝ) ≤ (M : ℝ) := by exact_mod_cast hx
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hM3 : (1 : ℝ) ≤ (M : ℝ) ^ 3 := by
    simpa using pow_le_pow_left₀ (show (0 : ℝ) ≤ 1 by norm_num) hM1 3
  have hpow : ∀ i : ℕ, i ≤ 3 → (x : ℝ) ^ i ≤ (M : ℝ) ^ 3 := by
    intro i hi
    have h1 : (x : ℝ) ^ i ≤ (M : ℝ) ^ i := pow_le_pow_left₀ hxR hxM i
    have h2 : (M : ℝ) ^ i ≤ (M : ℝ) ^ 3 := pow_le_pow_right₀ hM1 hi
    linarith
  have h := eval_cubic P h3 (x : ℤ)
  have hR : ((P.eval (x : ℤ) : ℤ) : ℝ) =
      ((P.coeff 0 : ℤ) : ℝ) + ((P.coeff 1 : ℤ) : ℝ) * (x : ℝ) +
        ((P.coeff 2 : ℤ) : ℝ) * (x : ℝ) ^ 2 + ((P.coeff 3 : ℤ) : ℝ) * (x : ℝ) ^ 3 := by
    rw [h]
    push_cast
    ring
  rw [hR]
  have h0 : |((P.coeff 0 : ℤ) : ℝ)| ≤ |((P.coeff 0 : ℤ) : ℝ)| * (M : ℝ) ^ 3 := by
    nlinarith [abs_nonneg (((P.coeff 0 : ℤ) : ℝ)), hM3]
  have h1 : |((P.coeff 1 : ℤ) : ℝ) * (x : ℝ)| ≤ |((P.coeff 1 : ℤ) : ℝ)| * (M : ℝ) ^ 3 := by
    rw [abs_mul, abs_of_nonneg hxR]
    exact mul_le_mul_of_nonneg_left (by simpa using hpow 1 (by norm_num)) (abs_nonneg _)
  have h2 : |((P.coeff 2 : ℤ) : ℝ) * (x : ℝ) ^ 2| ≤ |((P.coeff 2 : ℤ) : ℝ)| * (M : ℝ) ^ 3 := by
    rw [abs_mul, abs_of_nonneg (pow_nonneg hxR 2)]
    exact mul_le_mul_of_nonneg_left (hpow 2 (by norm_num)) (abs_nonneg _)
  have h3 : |((P.coeff 3 : ℤ) : ℝ) * (x : ℝ) ^ 3| ≤ |((P.coeff 3 : ℤ) : ℝ)| * (M : ℝ) ^ 3 := by
    rw [abs_mul, abs_of_nonneg (pow_nonneg hxR 3)]
    exact mul_le_mul_of_nonneg_left (hpow 3 (by norm_num)) (abs_nonneg _)
  have s1 := abs_add_le ((((P.coeff 0 : ℤ) : ℝ) + ((P.coeff 1 : ℤ) : ℝ) * (x : ℝ)) +
    ((P.coeff 2 : ℤ) : ℝ) * (x : ℝ) ^ 2) (((P.coeff 3 : ℤ) : ℝ) * (x : ℝ) ^ 3)
  have s2 := abs_add_le (((P.coeff 0 : ℤ) : ℝ) + ((P.coeff 1 : ℤ) : ℝ) * (x : ℝ))
    (((P.coeff 2 : ℤ) : ℝ) * (x : ℝ) ^ 2)
  have s3 := abs_add_le (((P.coeff 0 : ℤ) : ℝ)) (((P.coeff 1 : ℤ) : ℝ) * (x : ℝ))
  linarith [s1, s2, s3, h0, h1, h2, h3]

end Conjectures.Goldbach.CubicPairSumFibre_aux

namespace Conjectures.Goldbach

/-- Pair-sum fibres of a cubic: for every representation `P x + P y = t` of an integer `t`,
the symmetric factor `gsum (x + y)` divides the fixed integer `27 c3^2 t - residue`, which
depends only on `t` and on the coefficients of the polynomial. -/
theorem CubicPairSumFibre (c0 c1 c2 c3 : ℤ) {x y t : ℤ}
    (ht : (c0 + c1 * x + c2 * x ^ 2 + c3 * x ^ 3) +
        (c0 + c1 * y + c2 * y ^ 2 + c3 * y ^ 3) = t) :
    CubicPairSumFibre_aux.gsum c2 c3 (x + y) ∣
      27 * c3 ^ 2 * t - CubicPairSumFibre_aux.residue c0 c1 c2 c3 := by
  have hid := CubicPairSumFibre_aux.pair_sum_identity c0 c1 c2 c3 x y
  have hdiv : CubicPairSumFibre_aux.gsum c2 c3 (x + y) ∣
      CubicPairSumFibre_aux.fsum c0 c1 c2 c3 (x + y) - t := by
    refine ⟨x * y, ?_⟩
    have h1 : CubicPairSumFibre_aux.fsum c0 c1 c2 c3 (x + y) - t =
        (x * y) * CubicPairSumFibre_aux.gsum c2 c3 (x + y) := by
      linarith [hid, ht]
    rw [h1]
    ring
  exact CubicPairSumFibre_aux.residue_of_divisibility c0 c1 c2 c3 (x + y) t hdiv

end Conjectures.Goldbach
