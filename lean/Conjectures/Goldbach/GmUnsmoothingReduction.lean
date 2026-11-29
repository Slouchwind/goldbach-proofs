import Mathlib
import Conjectures.Goldbach.GmSmoothedExplicitFormula
import Conjectures.QuadraticPrimes.LeventDirichletZeroLine

/-!
Standalone tool module: reduction of a sharp twisted von Mangoldt sum to a smoothed sum.

This module is task agnostic. It packages the elementary reduction used by explicit
GRH bounds for twisted von Mangoldt sums, extracted from verified material and stated
with parameters (truncation points, smoothing window, character, zero set) left free:

* the sharp truncated sum of Lambda weighted by a Dirichlet character is bounded by the
  smoothed sum (truncated at exp (delta) times x) plus the Mangoldt mass of the two
  halves of the transition window;
* that window mass is at most (exp (delta) x - x exp (-delta) + 2) log (exp (delta) x);
* on the critical line, a zero sum with Mellin factors is bounded by sqrt (u) times the
  weighted sum of the factor norms (this is the shape needed by the explicit formula);
* the smoothing kernel has the exponential and the cubic decay bounds on the critical
  line.

Main theorem: `Conjectures.Goldbach.GmUnsmoothingReduction` (the sharp-to-smoothed
reduction). Reusable helpers live in `Conjectures.Goldbach.GmUnsmoothingReduction_aux`.

Community dependencies: `Conjectures.Goldbach.GmSmoothedExplicitFormula` and
`Conjectures.QuadraticPrimes.LeventDirichletZeroLine` (both already merged and verified).
-/

namespace Conjectures.Goldbach.GmUnsmoothingReduction_aux

open Finset

/-- The logarithm of the quotient falls below `-δ` once the index is below `x * exp (-δ)`. -/
theorem exp_log_arg_le_neg (x δ : ℝ) (hx : 0 < x) {n : ℕ} (hn : 1 ≤ n)
    (hnle : (n : ℝ) ≤ x * Real.exp (-δ)) : Real.log ((n : ℝ) / x) ≤ -δ := by
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  rw [show (-δ) = Real.log (Real.exp (-δ)) from (Real.log_exp _).symm]
  apply Real.log_le_log (by positivity)
  rw [div_le_iff₀ hx]
  simpa [mul_comm] using hnle

/-- Sharp truncated sums are controlled by the smoothed sum plus the Mangoldt mass
of the two halves of the transition window. -/
theorem sharp_le_smoothed
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (Φ : ℝ → ℝ) {x δ : ℝ} (hx : 1 ≤ x) (hδ : 0 < δ)
    (hΦ_one : ∀ w : ℝ, w ≤ -δ → Φ w = 1)
    (hΦ_nonneg : ∀ w : ℝ, 0 ≤ Φ w)
    (hΦ_le : ∀ w : ℝ, Φ w ≤ 1) :
    ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q)‖ ≤
      ‖∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * x⌋₊,
          ((ArithmeticFunction.vonMangoldt n * Φ (Real.log ((n : ℝ) / x)) : ℝ) : ℂ) *
            χ (n : ZMod q)‖ +
        (∑ n ∈ (Finset.Icc 1 ⌊Real.exp δ * x⌋₊) \ (Finset.Icc 1 ⌊x⌋₊),
          ArithmeticFunction.vonMangoldt n) +
        (∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter
            (fun n : ℕ => x * Real.exp (-δ) < (n : ℝ)),
          ArithmeticFunction.vonMangoldt n) := by
  classical
  have hx0 : (0 : ℝ) < x := by linarith
  have hexp : (1 : ℝ) ≤ Real.exp δ := Real.one_le_exp hδ.le
  have hST : Finset.Icc 1 ⌊x⌋₊ ⊆ Finset.Icc 1 ⌊Real.exp δ * x⌋₊ := by
    intro n hn
    simp only [Finset.mem_Icc] at hn ⊢
    exact ⟨hn.1, hn.2.trans (Nat.floor_mono (by nlinarith))⟩
  set f : ℕ → ℂ := fun n => (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q) with hf
  set g : ℕ → ℂ := fun n =>
    ((ArithmeticFunction.vonMangoldt n * Φ (Real.log ((n : ℝ) / x)) : ℝ) : ℂ) *
      χ (n : ZMod q) with hg
  have hg_le : ∀ n : ℕ, ‖g n‖ ≤ ArithmeticFunction.vonMangoldt n := by
    intro n
    have hnorm : ‖g n‖ =
        ArithmeticFunction.vonMangoldt n * Φ (Real.log ((n : ℝ) / x)) * ‖χ (n : ZMod q)‖ := by
      simp only [hg]
      rw [norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (hΦ_nonneg _))]
    rw [hnorm]
    calc ArithmeticFunction.vonMangoldt n * Φ (Real.log ((n : ℝ) / x)) * ‖χ (n : ZMod q)‖
        ≤ ArithmeticFunction.vonMangoldt n * 1 * 1 := by
          gcongr
          · exact hΦ_le _
          · exact DirichletCharacter.norm_le_one χ (n : ZMod q)
      _ = ArithmeticFunction.vonMangoldt n := by ring
  have hdiff_le : ∀ n : ℕ, ‖f n - g n‖ ≤ ArithmeticFunction.vonMangoldt n := by
    intro n
    have hz : f n - g n =
        ((ArithmeticFunction.vonMangoldt n * (1 - Φ (Real.log ((n : ℝ) / x))) : ℝ) : ℂ) *
          χ (n : ZMod q) := by
      simp only [hf, hg]
      push_cast
      ring
    rw [hz, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg
        (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg
          (by linarith [hΦ_le (Real.log ((n : ℝ) / x))]))]
    calc ArithmeticFunction.vonMangoldt n * (1 - Φ (Real.log ((n : ℝ) / x))) * ‖χ (n : ZMod q)‖
        ≤ ArithmeticFunction.vonMangoldt n * 1 * 1 := by
          gcongr
          · linarith [hΦ_nonneg (Real.log ((n : ℝ) / x))]
          · exact DirichletCharacter.norm_le_one χ (n : ZMod q)
      _ = ArithmeticFunction.vonMangoldt n := by ring
  have hdecomp : ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n =
      (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, g n) + ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (f n - g n) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun n _ => by ring)
  have hA : ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊, g n‖ ≤
      ‖∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * x⌋₊, g n‖ +
        ∑ n ∈ (Finset.Icc 1 ⌊Real.exp δ * x⌋₊) \ (Finset.Icc 1 ⌊x⌋₊),
          ArithmeticFunction.vonMangoldt n := by
    have hsd := Finset.sum_sdiff hST (f := g)
    have hsub : ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, g n =
        (∑ n ∈ Finset.Icc 1 ⌊Real.exp δ * x⌋₊, g n) -
          ∑ n ∈ (Finset.Icc 1 ⌊Real.exp δ * x⌋₊) \ (Finset.Icc 1 ⌊x⌋₊), g n :=
      eq_sub_iff_add_eq.mpr (by rw [add_comm]; exact hsd)
    rw [hsub]
    refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum (fun n _ => hg_le n))
  have hB : ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (f n - g n)‖ ≤
      ∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => x * Real.exp (-δ) < (n : ℝ)),
        ArithmeticFunction.vonMangoldt n := by
    have hvan : ∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter
        (fun n : ℕ => ¬ x * Real.exp (-δ) < (n : ℝ)), (f n - g n) = 0 := by
      refine Finset.sum_eq_zero (fun n hn => ?_)
      obtain ⟨hnS, hnle⟩ := Finset.mem_filter.mp hn
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hnS).1
      have hle : (n : ℝ) ≤ x * Real.exp (-δ) := not_lt.mp hnle
      have hΦ : Φ (Real.log ((n : ℝ) / x)) = 1 :=
        hΦ_one _ (exp_log_arg_le_neg x δ hx0 hn1 hle)
      have hfg : f n - g n = 0 := by
        simp only [hf, hg, hΦ]
        push_cast
        ring
      exact hfg
    have hpart : ∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter
        (fun n : ℕ => x * Real.exp (-δ) < (n : ℝ)), (f n - g n)
        = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (f n - g n) := by
      have hsplit := Finset.sum_filter_add_sum_filter_not (s := Finset.Icc 1 ⌊x⌋₊)
        (p := fun n : ℕ => x * Real.exp (-δ) < (n : ℝ)) (f := fun n => f n - g n)
      rw [hvan, add_zero] at hsplit
      exact hsplit
    rw [← hpart]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum (fun n _ => hdiff_le n))
  rw [hdecomp]
  refine (norm_add_le _ _).trans ?_
  linarith [hA, hB]

/-- The Mangoldt mass of the two halves of the transition window is at most the
length of the window times the logarithm of its right endpoint. -/
theorem window_mass_le {x δ : ℝ} (hx : 1 ≤ x) (hδ : 0 < δ) :
    (∑ n ∈ (Finset.Icc 1 ⌊Real.exp δ * x⌋₊) \ (Finset.Icc 1 ⌊x⌋₊),
        ArithmeticFunction.vonMangoldt n) +
      (∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => x * Real.exp (-δ) < (n : ℝ)),
        ArithmeticFunction.vonMangoldt n)
      ≤ (Real.exp δ * x - x * Real.exp (-δ) + 2) * Real.log (Real.exp δ * x) := by
  classical
  have hx0 : (0 : ℝ) < x := by linarith
  have hexp1 : (1 : ℝ) ≤ Real.exp δ := Real.one_le_exp hδ.le
  have hexpneg : Real.exp (-δ) ≤ 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (by linarith)
  have hlog0 : 0 ≤ Real.log (Real.exp δ * x) := by
    apply Real.log_nonneg
    nlinarith
  have hA'le : ⌊x * Real.exp (-δ)⌋₊ ≤ ⌊x⌋₊ := Nat.floor_mono (by nlinarith)
  have hAB : ⌊x⌋₊ ≤ ⌊Real.exp δ * x⌋₊ := Nat.floor_mono (by nlinarith)
  have hterm : ∀ n ∈ Finset.Icc 1 ⌊Real.exp δ * x⌋₊,
      ArithmeticFunction.vonMangoldt n ≤ Real.log (Real.exp δ * x) := by
    intro n hn
    obtain ⟨hn1, hnB⟩ := Finset.mem_Icc.mp hn
    refine ArithmeticFunction.vonMangoldt_le_log.trans ?_
    apply Real.log_le_log (by exact_mod_cast hn1)
    have h1 : (n : ℝ) ≤ (⌊Real.exp δ * x⌋₊ : ℝ) := by exact_mod_cast hnB
    have h2 : (⌊Real.exp δ * x⌋₊ : ℝ) ≤ Real.exp δ * x := Nat.floor_le (by positivity)
    linarith
  have hcard1 : ((Finset.Icc 1 ⌊Real.exp δ * x⌋₊) \ (Finset.Icc 1 ⌊x⌋₊)).card
      = ⌊Real.exp δ * x⌋₊ - ⌊x⌋₊ := by
    have hsub : Finset.Icc 1 ⌊x⌋₊ ⊆ Finset.Icc 1 ⌊Real.exp δ * x⌋₊ := by
      intro n hn
      obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hn
      exact Finset.mem_Icc.mpr ⟨h1, h2.trans hAB⟩
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, Nat.card_Icc, Nat.card_Icc]
    omega
  have hcard2 : ((Finset.Icc 1 ⌊x⌋₊).filter
      (fun n : ℕ => x * Real.exp (-δ) < (n : ℝ))).card ≤ ⌊x⌋₊ - ⌊x * Real.exp (-δ)⌋₊ := by
    have hsub : (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => x * Real.exp (-δ) < (n : ℝ)) ⊆
        Finset.Icc (⌊x * Real.exp (-δ)⌋₊ + 1) ⌊x⌋₊ := by
      intro n hn
      obtain ⟨hnS, hgt⟩ := Finset.mem_filter.mp hn
      obtain ⟨hn1, hnA⟩ := Finset.mem_Icc.mp hnS
      have hA'def : (⌊x * Real.exp (-δ)⌋₊ : ℝ) ≤ x * Real.exp (-δ) :=
        Nat.floor_le (by positivity)
      have hlt : (⌊x * Real.exp (-δ)⌋₊ : ℝ) < (n : ℝ) := lt_of_le_of_lt hA'def hgt
      exact Finset.mem_Icc.mpr ⟨by exact_mod_cast hlt, hnA⟩
    calc _ ≤ (Finset.Icc (⌊x * Real.exp (-δ)⌋₊ + 1) ⌊x⌋₊).card := Finset.card_le_card hsub
      _ = ⌊x⌋₊ - ⌊x * Real.exp (-δ)⌋₊ := by
          rw [Nat.card_Icc]
          omega
  have hsum1 : (∑ n ∈ (Finset.Icc 1 ⌊Real.exp δ * x⌋₊) \ (Finset.Icc 1 ⌊x⌋₊),
        ArithmeticFunction.vonMangoldt n)
      ≤ ((⌊Real.exp δ * x⌋₊ - ⌊x⌋₊ : ℕ) : ℝ) * Real.log (Real.exp δ * x) := by
    have h := Finset.sum_le_card_nsmul ((Finset.Icc 1 ⌊Real.exp δ * x⌋₊) \ (Finset.Icc 1 ⌊x⌋₊))
      ArithmeticFunction.vonMangoldt (Real.log (Real.exp δ * x)) (by
        intro n hn
        exact hterm n (Finset.sdiff_subset hn))
    rw [nsmul_eq_mul, hcard1] at h
    exact h
  have hsum2 : (∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => x * Real.exp (-δ) < (n : ℝ)),
        ArithmeticFunction.vonMangoldt n)
      ≤ ((⌊x⌋₊ - ⌊x * Real.exp (-δ)⌋₊ : ℕ) : ℝ) * Real.log (Real.exp δ * x) := by
    have h := Finset.sum_le_card_nsmul
      ((Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => x * Real.exp (-δ) < (n : ℝ)))
      ArithmeticFunction.vonMangoldt (Real.log (Real.exp δ * x)) (by
        intro n hn
        obtain ⟨hnS, _⟩ := Finset.mem_filter.mp hn
        exact hterm n (Finset.mem_Icc.mpr
          ⟨(Finset.mem_Icc.mp hnS).1, (Finset.mem_Icc.mp hnS).2.trans hAB⟩))
    have hc : ((((Finset.Icc 1 ⌊x⌋₊).filter
        (fun n : ℕ => x * Real.exp (-δ) < (n : ℝ))).card : ℕ) : ℝ)
        ≤ ((⌊x⌋₊ - ⌊x * Real.exp (-δ)⌋₊ : ℕ) : ℝ) := by exact_mod_cast hcard2
    calc _ ≤ (((Finset.Icc 1 ⌊x⌋₊).filter
            (fun n : ℕ => x * Real.exp (-δ) < (n : ℝ))).card : ℝ) * Real.log (Real.exp δ * x) := by
          simpa [nsmul_eq_mul] using h
      _ ≤ _ := mul_le_mul_of_nonneg_right hc hlog0
  have hBA : ((⌊Real.exp δ * x⌋₊ - ⌊x⌋₊ : ℕ) : ℝ) + ((⌊x⌋₊ - ⌊x * Real.exp (-δ)⌋₊ : ℕ) : ℝ)
      = ((⌊Real.exp δ * x⌋₊ - ⌊x * Real.exp (-δ)⌋₊ : ℕ) : ℝ) := by
    have hnat : (⌊Real.exp δ * x⌋₊ - ⌊x⌋₊) + (⌊x⌋₊ - ⌊x * Real.exp (-δ)⌋₊)
        = ⌊Real.exp δ * x⌋₊ - ⌊x * Real.exp (-δ)⌋₊ := by omega
    rw [← Nat.cast_add, hnat]
  have hBA' : ((⌊Real.exp δ * x⌋₊ - ⌊x * Real.exp (-δ)⌋₊ : ℕ) : ℝ)
      ≤ Real.exp δ * x - x * Real.exp (-δ) + 1 := by
    have h1 : (⌊Real.exp δ * x⌋₊ : ℝ) ≤ Real.exp δ * x := Nat.floor_le (by positivity)
    have h2 : (⌊x * Real.exp (-δ)⌋₊ : ℝ) > x * Real.exp (-δ) - 1 :=
      Nat.sub_one_lt_floor (x * Real.exp (-δ))
    have h3 : ⌊x * Real.exp (-δ)⌋₊ ≤ ⌊Real.exp δ * x⌋₊ := hA'le.trans hAB
    rw [Nat.cast_sub h3]
    linarith
  have htotal : (∑ n ∈ (Finset.Icc 1 ⌊Real.exp δ * x⌋₊) \ (Finset.Icc 1 ⌊x⌋₊),
        ArithmeticFunction.vonMangoldt n) +
      (∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => x * Real.exp (-δ) < (n : ℝ)),
        ArithmeticFunction.vonMangoldt n)
      ≤ ((⌊Real.exp δ * x⌋₊ - ⌊x * Real.exp (-δ)⌋₊ : ℕ) : ℝ) * Real.log (Real.exp δ * x) := by
    calc _ ≤ ((⌊Real.exp δ * x⌋₊ - ⌊x⌋₊ : ℕ) : ℝ) * Real.log (Real.exp δ * x) +
          ((⌊x⌋₊ - ⌊x * Real.exp (-δ)⌋₊ : ℕ) : ℝ) * Real.log (Real.exp δ * x) := add_le_add hsum1 hsum2
      _ = _ := by rw [← add_mul, hBA]
  refine htotal.trans ?_
  have hlog0' : (0:ℝ) ≤ Real.log (Real.exp δ * x) := hlog0
  nlinarith [hBA', hlog0', Nat.cast_nonneg (α := ℝ) (⌊Real.exp δ * x⌋₊ - ⌊x * Real.exp (-δ)⌋₊),
    mul_nonneg (Nat.cast_nonneg (α := ℝ) (⌊Real.exp δ * x⌋₊ - ⌊x * Real.exp (-δ)⌋₊)) hlog0']
/-- On the critical line the weighted zero sum is exactly `sqrt u` times the
sum of the real weights divided by the zero moduli. -/
theorem zero_sum_norm_le
    (H : ∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ),
      0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2)
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (Z : Finset ℂ) (Mm : ℂ → ℂ) {u : ℝ} (hu : 1 ≤ u)
    (hZ : ∀ s ∈ Z, 0 < s.re ∧ s.re < 1 ∧ DirichletCharacter.LFunction χ s = 0) :
    ‖∑ s ∈ Z, ((analyticOrderNatAt χ.LFunction s : ℕ) : ℂ) * (u : ℂ) ^ s * Mm s / s‖ ≤
      Real.sqrt u * ∑ s ∈ Z, (analyticOrderNatAt χ.LFunction s : ℝ) * ‖Mm s‖ / ‖s‖ := by
  classical
  have hu0 : (0 : ℝ) < u := by linarith
  have hterm : ∀ s ∈ Z,
      ‖((analyticOrderNatAt χ.LFunction s : ℕ) : ℂ) * (u : ℂ) ^ s * Mm s / s‖ =
        (analyticOrderNatAt χ.LFunction s : ℝ) * ‖Mm s‖ / ‖s‖ * Real.sqrt u := by
    intro s hs
    obtain ⟨h0, h1, h2⟩ := hZ s hs
    have hre : s.re = 1 / 2 := H q χ s h0 h1 h2
    have hnorm : ‖(u : ℂ) ^ s‖ = Real.sqrt u := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hu0, hre, Real.sqrt_eq_rpow]
    rw [Complex.norm_div, Complex.norm_mul, Complex.norm_mul, hnorm, Complex.norm_natCast]
    ring
  calc ‖∑ s ∈ Z, ((analyticOrderNatAt χ.LFunction s : ℕ) : ℂ) * (u : ℂ) ^ s * Mm s / s‖
      ≤ ∑ s ∈ Z, ‖((analyticOrderNatAt χ.LFunction s : ℕ) : ℂ) * (u : ℂ) ^ s * Mm s / s‖ :=
        norm_sum_le _ _
    _ = ∑ s ∈ Z, (analyticOrderNatAt χ.LFunction s : ℝ) * ‖Mm s‖ / ‖s‖ * Real.sqrt u :=
        Finset.sum_congr rfl hterm
    _ = Real.sqrt u * ∑ s ∈ Z, (analyticOrderNatAt χ.LFunction s : ℝ) * ‖Mm s‖ / ‖s‖ := by
        rw [← Finset.sum_mul]
        ring
/-- The exponential bound for the smoothing kernel on the critical line. -/
theorem kernel_norm_le_exp {δ : ℝ} (hδ : 0 < δ) {s : ℂ} (hs : s.re = 1 / 2) (hs0 : s ≠ 0) :
    ‖((Complex.exp (((δ / 2 : ℝ) : ℂ) * s) - Complex.exp (((-(δ / 2) : ℝ) : ℂ) * s)) /
        ((δ : ℂ) * s)) ^ 2‖ ≤ Real.exp (δ / 2) := by
  obtain ⟨heq, hb⟩ := Conjectures.Goldbach.GmSmoothingKernelMellin δ s hδ hs0
  rw [← heq]
  refine (hb.trans (min_le_left _ _)).trans_eq ?_
  rw [hs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  ring_nf

/-- The polynomial decay bound for the smoothing kernel on the critical line. -/
theorem kernel_norm_le_cube {δ : ℝ} (hδ : 0 < δ) {s : ℂ} (hs : s.re = 1 / 2) (hs0 : s ≠ 0) :
    ‖((Complex.exp (((δ / 2 : ℝ) : ℂ) * s) - Complex.exp (((-(δ / 2) : ℝ) : ℂ) * s)) /
        ((δ : ℂ) * s)) ^ 2‖ ≤ 4 * Real.exp (δ / 2) / (δ ^ 2 * ‖s‖ ^ 2) := by
  obtain ⟨heq, hb⟩ := Conjectures.Goldbach.GmSmoothingKernelMellin δ s hδ hs0
  rw [← heq]
  refine (hb.trans (min_le_right _ _)).trans_eq ?_
  rw [hs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  ring_nf
end Conjectures.Goldbach.GmUnsmoothingReduction_aux

namespace Conjectures.Goldbach

/-- Sharp-to-smoothed reduction for twisted von Mangoldt sums.

For any Dirichlet character `chi` modulo `q`, any nonnegative smoothing function `Phi`
which is bounded by `1` and equals 1 on the interval (-inf, -delta], and any `x >= 1`, the sharp
sum of `Lambda` weighted by `chi` up to `x` is bounded by the smoothed sum up to
`exp (delta) * x` plus the Mangoldt mass of the two transition windows. -/
theorem GmUnsmoothingReduction
    {q : Nat} [NeZero q] (chi : DirichletCharacter Complex q)
    (Phi : Real → Real) {x delta : Real} (hx : 1 ≤ x) (hdelta : 0 < delta)
    (hPhi_one : ∀ w : Real, w ≤ -delta → Phi w = 1)
    (hPhi_nonneg : ∀ w : Real, 0 ≤ Phi w)
    (hPhi_le : ∀ w : Real, Phi w ≤ 1) :
    ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (ArithmeticFunction.vonMangoldt n : Complex) * chi (n : ZMod q)‖ ≤
      ‖∑ n ∈ Finset.Icc 1 ⌊Real.exp delta * x⌋₊,
          ((ArithmeticFunction.vonMangoldt n * Phi (Real.log ((n : Real) / x)) : Real) : Complex) *
            chi (n : ZMod q)‖ +
        (∑ n ∈ (Finset.Icc 1 ⌊Real.exp delta * x⌋₊) \ (Finset.Icc 1 ⌊x⌋₊),
          ArithmeticFunction.vonMangoldt n) +
        (∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter
            (fun n : Nat => x * Real.exp (-delta) < (n : Real)),
          ArithmeticFunction.vonMangoldt n) :=
  GmUnsmoothingReduction_aux.sharp_le_smoothed chi Phi hx hdelta hPhi_one hPhi_nonneg hPhi_le

end Conjectures.Goldbach
