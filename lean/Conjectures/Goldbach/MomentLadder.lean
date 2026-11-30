import Mathlib

/-!
Standalone tool module: a moment ladder for finite exponential sums.

For a finite index type `ι`, a real phase function `f : ι -> R` and `t : R` put

  `K t = sum i, exp (2 * pi * I * f i * t)`.

Each summand has unit modulus, hence `norm (K t) <= card iota` for every `t`, and therefore

  `norm (K t) ^ (2 * s) <= (card iota) ^ (2 * s - 2 * u) * norm (K t) ^ (2 * u)`   for `u <= s`.

Integrating, a bound for the `2u`-th moment gives a bound for the `2s`-th moment. The main
theorem is the case `(s, u) = (4, 3)`: an eighth-moment bound follows from a sixth-moment
bound, with an explicit factor `(card iota) ^ 2`.

Main theorem: `Conjectures.Goldbach.MomentLadder`. Reusable helpers live in
`Conjectures.Goldbach.MomentLadder_aux`.

Community dependencies: none (Mathlib only).
-/

namespace Conjectures.Goldbach.MomentLadder_aux

open MeasureTheory

variable {ι : Type*} [Fintype ι]

/-- The exponential sum `t => sum i, exp (2 * pi * I * (f i) * t)`. -/
noncomputable def expPoly (f : ι → ℝ) (t : ℝ) : ℂ :=
  ∑ i, Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((f i : ℝ) : ℂ) * (t : ℂ))

omit [Fintype ι] in
/-- Each summand has unit modulus. -/
theorem norm_exp_term (f : ι → ℝ) (t : ℝ) (i : ι) :
    ‖Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((f i : ℝ) : ℂ) * (t : ℂ))‖ = 1 := by
  rw [Complex.norm_exp]
  have hre : (2 * (Real.pi : ℂ) * Complex.I * ((f i : ℝ) : ℂ) * (t : ℂ)).re = 0 := by
    simp [Complex.mul_re, Complex.mul_im]
  rw [hre, Real.exp_zero]

/-- The exponential sum is bounded by the number of terms. -/
theorem norm_expPoly_le_card (f : ι → ℝ) (t : ℝ) :
    ‖expPoly f t‖ ≤ (Fintype.card ι : ℝ) := by
  have h : ‖expPoly f t‖
      ≤ ∑ i, ‖Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((f i : ℝ) : ℂ) * (t : ℂ))‖ := by
    simpa [expPoly] using
      (norm_sum_le (Finset.univ : Finset ι)
        (fun i => Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((f i : ℝ) : ℂ) * (t : ℂ))))
  calc ‖expPoly f t‖
      ≤ ∑ i, ‖Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((f i : ℝ) : ℂ) * (t : ℂ))‖ := h
    _ = ∑ _i : ι, (1 : ℝ) := Finset.sum_congr rfl (fun i _ => norm_exp_term f t i)
    _ = (Fintype.card ι : ℝ) := by simp

/-- The exponential sum is continuous in `t`. -/
theorem continuous_expPoly (f : ι → ℝ) : Continuous (expPoly f) := by
  unfold expPoly
  fun_prop

/-- Pointwise comparison of the eighth and sixth powers of the modulus. -/
theorem norm_pow_eight_le (f : ι → ℝ) (t : ℝ) :
    ‖expPoly f t‖ ^ 8 ≤ (Fintype.card ι : ℝ) ^ 2 * ‖expPoly f t‖ ^ 6 := by
  have h1 : ‖expPoly f t‖ ≤ (Fintype.card ι : ℝ) := norm_expPoly_le_card f t
  have h0 : (0 : ℝ) ≤ ‖expPoly f t‖ := norm_nonneg _
  calc ‖expPoly f t‖ ^ 8 = ‖expPoly f t‖ ^ 2 * ‖expPoly f t‖ ^ 6 := by ring
    _ ≤ (Fintype.card ι : ℝ) ^ 2 * ‖expPoly f t‖ ^ 6 :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h0 h1 2) (pow_nonneg h0 6)

/-- The eighth moment is bounded by the sixth moment times the square of the cardinality. -/
theorem integral_pow_eight_le (f : ι → ℝ) :
    (∫ t in (0 : ℝ)..1, ‖expPoly f t‖ ^ 8)
      ≤ (Fintype.card ι : ℝ) ^ 2 * (∫ t in (0 : ℝ)..1, ‖expPoly f t‖ ^ 6) := by
  have h8 : Continuous (fun t : ℝ => ‖expPoly f t‖ ^ 8) := (continuous_expPoly f).norm.pow 8
  have h6 : Continuous (fun t : ℝ => ‖expPoly f t‖ ^ 6) := (continuous_expPoly f).norm.pow 6
  have hmono : ∀ x ∈ Set.Icc (0 : ℝ) 1, ‖expPoly f x‖ ^ 8
      ≤ (Fintype.card ι : ℝ) ^ 2 * ‖expPoly f x‖ ^ 6 := fun x _ => norm_pow_eight_le f x
  have h6' : Continuous (fun t : ℝ => (Fintype.card ι : ℝ) ^ 2 * ‖expPoly f t‖ ^ 6) :=
    continuous_const.mul h6
  calc (∫ t in (0 : ℝ)..1, ‖expPoly f t‖ ^ 8)
      ≤ ∫ t in (0 : ℝ)..1, (Fintype.card ι : ℝ) ^ 2 * ‖expPoly f t‖ ^ 6 :=
        intervalIntegral.integral_mono_on (μ := volume) (by norm_num)
          (h8.intervalIntegrable 0 1) (h6'.intervalIntegrable 0 1) hmono
    _ = (Fintype.card ι : ℝ) ^ 2 * (∫ t in (0 : ℝ)..1, ‖expPoly f t‖ ^ 6) :=
        intervalIntegral.integral_const_mul _ _

end Conjectures.Goldbach.MomentLadder_aux

namespace Conjectures.Goldbach

/-- Moment ladder: the eighth moment of a finite exponential sum is controlled by the sixth
moment times the square of the number of terms. -/
theorem MomentLadder {ι : Type*} [Fintype ι] (f : ι → ℝ) :
    (∫ t in (0 : ℝ)..1, ‖MomentLadder_aux.expPoly f t‖ ^ 8)
      ≤ (Fintype.card ι : ℝ) ^ 2 *
        (∫ t in (0 : ℝ)..1, ‖MomentLadder_aux.expPoly f t‖ ^ 6) :=
  MomentLadder_aux.integral_pow_eight_le f

end Conjectures.Goldbach
