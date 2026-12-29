/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Tactic.IntervalCases
public import IncidenceBoundAbovePseudolineArrangements.Chord
public import IncidenceBoundAbovePseudolineArrangements.Local
public import IncidenceBoundAbovePseudolineArrangements.Profile

/-!
# The Fourier signs

Shifting the absolutely convergent chord series gives the series for the
chord times the corrected kernel. Only the first harmonics may contribute
positively to the quadratic form.
-/

@[expose] public section
noncomputable section
namespace IncidenceBoundAbovePseudolineArrangements.Harmonic
open Complex
open scoped Real ComplexConjugate

/-- Sum of the two shifts corresponding to twice the cosine. -/
def side (m k : ℤ) := coeff (m-k) + coeff (m+k)

/-- Fourier coefficients of half the chord times β + F, scaled by π/2. -/
def spectrum (m : ℤ) : ℝ := beta*coeff m +
  (997480*side m 1 + 33453*side m 2 + 7875*side m 4 +
    2520*side m 5 + 21672*side m 6) / 2000000

theorem spectrum_zero : spectrum 0 = 0 := by norm_num [spectrum, beta, side, coeff]

set_option maxHeartbeats 1200000 in
theorem spectrum_negative (m : ℤ) (h₀ : m ≠ 0) (h₁ : m ≠ 1) (h₂ : m ≠ -1) :
    spectrum m < 0 := by
  by_cases h : -6 ≤ m ∧ m ≤ 6
  · obtain ⟨hl,hu⟩ := h
    interval_cases m <;> first | contradiction | norm_num [spectrum, beta, side, coeff]
  have hs (k : ℤ) (hl : 1 ≤ k) (hu : k ≤ 6) : side m k < 0 :=
    add_neg (coeff_neg _ (by omega)) (coeff_neg _ (by omega))
  unfold spectrum
  linarith only [mul_neg_of_pos_of_neg beta_bounds.1 (coeff_neg m h₀),
    hs 1 (by decide) (by decide), hs 2 (by decide) (by decide),
    hs 4 (by decide) (by decide), hs 5 (by decide) (by decide), hs 6 (by decide) (by decide)]

theorem char_sub (x y : AddCircle π) (m : ℤ) :
    fourier m (x-y) = fourier m x * conj (fourier m y) := by
  simp only [fourier_apply, sub_eq_add_neg, smul_add, smul_neg, AddCircle.toCircle_add,
    Circle.coe_mul, AddCircle.toCircle_neg, Circle.coe_inv_eq_conj]

private theorem shifted (x : AddCircle π) (k : ℤ) :
    HasSum (fun m => ((2/π * coeff (m-k) : ℝ) : ℂ) * fourier m x)
      (chord x * fourier k x) := by
  have hs := (Equiv.subRight k).hasSum_iff.mpr ((chord_series x).mul_right (fourier k x))
  refine hs.congr_fun fun m => ?_
  change _ = ((2/π * coeff (m-k) : ℝ) : ℂ) * fourier (m-k) x * fourier k x
  rw [mul_assoc, ← fourier_add, sub_add_cancel]

private theorem shifted_pair (x : AddCircle π) (k : ℤ) (a : ℝ) :
    HasSum (fun m => ((2/π * (a * side m k / 2000000) : ℝ) : ℂ) * fourier m x)
      (chord x * ((a * (fourier k x).re / 1000000 : ℝ) : ℂ)) := by
  have h := ((shifted x k).add (shifted x (-k))).mul_right ((a : ℂ)/2000000)
  have he : (chord x * fourier k x + chord x * fourier (-k) x) * ((a : ℂ)/2000000) =
      chord x * ((a * (fourier k x).re / 1000000 : ℝ) : ℂ) := by
    rw [fourier_neg, ← mul_add, add_conj]
    push_cast
    ring
  rw [he] at h
  refine h.congr_fun fun m => ?_
  simp only [side, sub_neg_eq_add]
  push_cast
  ring

private theorem char_nat (x : AddCircle π) (k : ℕ) :
    fourier (k : ℤ) x = (fourier 1 x)^k := by
  induction k with
  | zero => rw [Nat.cast_zero, fourier_zero, pow_zero]
  | succ k ih => rw [Nat.cast_succ, fourier_add, ih, pow_succ]

set_option maxHeartbeats 800000 in
theorem spectrum_series (x y : AddCircle π) :
    HasSum (fun m => ((2/π * spectrum m : ℝ) : ℂ) * fourier m (x-y))
      (chord (x-y) * ((beta + kernel (fourier 1 x) (fourier 1 y) : ℝ) : ℂ)) := by
  let z := x-y
  have h := ((((((chord_series z).mul_right (beta : ℂ)).add (shifted_pair z 1 997480)).add
    (shifted_pair z 2 33453)).add (shifted_pair z 4 7875)).add
    (shifted_pair z 5 2520)).add (shifted_pair z 6 21672)
  convert h.congr_fun (g := fun m => ((2/π * spectrum m : ℝ) : ℂ) * fourier m (x-y))
    (fun m => by unfold spectrum z; push_cast; ring) using 1
  have hc (n : ℕ) : fourier (n : ℤ) z = (fourier 1 x * conj (fourier 1 y))^n := by
    rw [char_nat, char_sub]
  have h₂ := hc 2
  have h₄ := hc 4
  have h₅ := hc 5
  have h₆ := hc 6
  norm_num only [Nat.cast_ofNat] at h₂ h₄ h₅ h₆
  rw [h₂,h₄,h₅,h₆,show fourier 1 z = _ from char_sub x y 1]
  unfold kernel z
  push_cast
  ring

end IncidenceBoundAbovePseudolineArrangements.Harmonic
