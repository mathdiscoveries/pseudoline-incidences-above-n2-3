/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Tactic.LinearCombination

/-!
# Fourier expansion of half a chord

On the circle of period π half the chord from the identity is |sin x|.
We integrate against the Fourier characters by exhibiting an antiderivative
on [0,π]. Absolute summability then gives pointwise convergence.
-/

@[expose] public section
noncomputable section
namespace IncidenceBoundAbovePseudolineArrangements.Harmonic
open Complex Filter
open scoped Real

local instance : Fact (0 < π) := ⟨Real.pi_pos⟩

/-- Real Fourier coefficients of the chord function, scaled by π/2. -/
def coeff (m : ℤ) : ℝ := 1/(1-4*(m : ℝ)^2)

/-- Half the chord length as a continuous complex-valued function. -/
def chord : C(AddCircle π, ℂ) :=
  ⟨fun x => ((‖fourier 1 x - 1‖ / 2 : ℝ) : ℂ), by fun_prop⟩

theorem chord_coe (x : ℝ) : chord (x : AddCircle π) = (|Real.sin x| : ℝ) := by
  change ((‖fourier 1 (x : AddCircle π) - 1‖ / 2 : ℝ) : ℂ) = _
  rw [fourier_coe_apply, Int.cast_one,
    show 2*(π : ℂ)*I*1*x/π = I*((2*x : ℝ) : ℂ) by push_cast; field_simp,
    norm_exp_I_mul_ofReal_sub_one, mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0),
    Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
    mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)]

private theorem sq_int (m : ℤ) (hm : m ≠ 0) : (1 : ℝ) ≤ (m : ℝ)^2 := by
  have ha : (1 : ℤ) ≤ |m| := by exact Int.add_one_le_of_lt (abs_pos.mpr hm)
  have hb : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast ha
  nlinarith [sq_abs (m : ℝ)]

theorem coeff_neg (m : ℤ) (hm : m ≠ 0) : coeff m < 0 :=
  div_neg_of_pos_of_neg one_pos (by linarith [sq_int m hm])

theorem coeff_summable : Summable coeff := by
  refine Summable.of_norm_bounded_eventually
    (Real.summable_one_div_int_pow (p := 2) |>.mpr (by decide)) ?_
  filter_upwards [eventually_cofinite_ne (0 : ℤ)] with m hm
  rw [Real.norm_eq_abs, abs_of_neg (coeff_neg m hm), coeff, ← div_neg_eq_neg_div]
  have hs := sq_int m hm
  exact one_div_le_one_div_of_le (by linarith) (by linarith)

private theorem primitive (m : ℤ) (x : ℝ) :
    HasDerivAt (fun y : ℝ => fourier (-m) (y : AddCircle π) *
        (-Real.cos y - (2*I*m : ℂ)*Real.sin y) * (coeff m : ℂ))
      (fourier (-m) (x : AddCircle π) * (Real.sin x : ℂ)) x := by
  have ht : 1 - 4*(m : ℝ)^2 ≠ 0 := by
    by_cases h : m = 0
    · simp [h]
    · linarith [sq_int m h]
  have ht' : 1 - 4*(m : ℂ)^2 ≠ 0 := by exact_mod_cast ht
  have h := ((hasDerivAt_fourier_neg π m x).mul
    ((Real.hasDerivAt_cos x).ofReal_comp.neg.sub
      ((Real.hasDerivAt_sin x).ofReal_comp.const_mul (2*I*m)))).mul_const (coeff m : ℂ)
  convert h using 1
  simp only [Pi.sub_apply, Pi.neg_apply, coeff, ofReal_div, ofReal_one, ofReal_sub, ofReal_mul, ofReal_ofNat,
    ofReal_pow, ofReal_intCast, ofReal_neg]
  rw [mul_one_div, eq_div_iff ht']
  field_simp
  ring_nf
  simp only [I_sq]
  ring

theorem chord_coeff (m : ℤ) : fourierCoeff chord m = ((2/π * coeff m : ℝ) : ℂ) := by
  rw [fourierCoeff_eq_intervalIntegral _ _ 0, zero_add]
  have hi : (∫ x in (0 : ℝ)..π, fourier (-m) (x : AddCircle π) • chord x) =
      ∫ x in (0 : ℝ)..π, fourier (-m) (x : AddCircle π) * (Real.sin x : ℂ) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le Real.pi_pos.le] at hx
    dsimp only
    rw [chord_coe, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hx.1 hx.2), smul_eq_mul]
  rw [hi, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => primitive m x)
    (by apply Continuous.intervalIntegrable; fun_prop)]
  rw [AddCircle.coe_period, AddCircle.coe_zero, fourier_eval_zero, Real.cos_pi, Real.sin_pi,
    Real.cos_zero, Real.sin_zero, real_smul]
  push_cast
  ring

theorem chord_series (x : AddCircle π) :
    HasSum (fun m => ((2/π * coeff m : ℝ) : ℂ) * fourier m x) (chord x) := by
  have hs : Summable (fourierCoeff chord) := by
    rw [show fourierCoeff chord = fun m => ((2/π * coeff m : ℝ) : ℂ) from funext chord_coeff]
    exact Complex.summable_ofReal.mpr (coeff_summable.mul_left _)
  simpa only [chord_coeff, smul_eq_mul] using
    has_pointwise_sum_fourier_series_of_summable (f := chord) hs x

end IncidenceBoundAbovePseudolineArrangements.Harmonic
