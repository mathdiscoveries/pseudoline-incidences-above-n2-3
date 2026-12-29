/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import IncidenceBoundAbovePseudolineArrangements.Balance
public import IncidenceBoundAbovePseudolineArrangements.Spectrum

/-!
# Determinant inequality

After balancing the vectors, the two exceptional Fourier modes vanish.
The other modes contribute nonpositive multiples of squared norms. The
phases used in the conclusion are doubled directions of the balanced vectors.
-/

public section
namespace IncidenceBoundAbovePseudolineArrangements.Harmonic
open Complex Finset
open scoped Real ComplexConjugate

private theorem cancel_phase (x : ℂ) : conj x * phase x = x := by
  by_cases h : x = 0
  · simp [h]
  apply mul_left_cancel₀ h
  rw [← mul_assoc, mul_conj, normSq_eq_norm_sq, phase_mul, sq]

theorem area_phase (x y : ℂ) :
    ‖x‖ * ‖y‖ * (‖phase x * conj (phase y) - 1‖/2) = |area x y| := by
  have he : conj (x * conj y) * (phase x * conj (phase y) - 1) =
      x * conj y - conj (x * conj y) := by
    rw [mul_sub, mul_one]
    congr 1
    calc
      _ = (conj x * phase x) * conj (conj y * phase y) := by simp only [map_mul]; ring
      _ = _ := by rw [cancel_phase,cancel_phase]
  have ha : (x * conj y).im = -area x y := by simp [area]; ring
  rw [sub_conj, ha] at he
  have h := congrArg norm he
  rw [norm_mul, norm_conj, norm_mul, norm_conj, norm_mul, norm_I, mul_one, norm_real,
    Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h
  linarith

private theorem represent (z : ℂ) (hz : ‖z‖ = 1) :
    ∃ x : AddCircle π, fourier 1 x = z := by
  have hn := Real.pi_pos.ne'
  let u : Circle := ⟨z, by change z ∈ Metric.sphere (0 : ℂ) 1; simpa [Metric.mem_sphere] using hz⟩
  obtain ⟨x,h⟩ := (AddCircle.homeomorphCircle hn).surjective u
  rw [AddCircle.homeomorphCircle_apply] at h
  exact ⟨x, by rw [fourier_one,h]⟩

variable {r : ℕ}

private theorem gram (w : Fin r → ℝ) (x : Fin r → AddCircle π) (m : ℤ) (c : ℂ) :
    (∑ i, ∑ j, ((w i : ℂ)*w j)*(c * fourier m (x i - x j))) =
      c * ((‖∑ i, (w i : ℂ) * fourier m (x i)‖^2 : ℝ) : ℂ) := by
  rw [cast_square, map_sum, sum_mul, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [char_sub,map_mul,conj_ofReal]
  ring

private theorem nonpositive (w : Fin r → ℝ) (x : Fin r → AddCircle π)
    (hx : ∑ i, (w i : ℂ) * fourier 1 (x i) = 0) :
    (∑ i, ∑ j, w i * w j * (‖fourier 1 (x i - x j) - 1‖ / 2) *
      (beta + kernel (fourier 1 (x i)) (fourier 1 (x j)))) ≤ 0 := by
  let M (m : ℤ) := ∑ i, (w i : ℂ) * fourier m (x i)
  have hs := hasSum_sum (s := univ) fun i _ => hasSum_sum (s := univ) fun j _ =>
    (spectrum_series (x i) (x j)).mul_left ((w i : ℂ)*w j)
  have h : HasSum (fun m => (2/π * spectrum m) * ‖M m‖^2)
      (∑ i, ∑ j, w i * w j * (‖fourier 1 (x i - x j) - 1‖ / 2) *
        (beta + kernel (fourier 1 (x i)) (fourier 1 (x j)))) := by
    apply Complex.hasSum_ofReal.mp
    simp only [ofReal_sum, ofReal_mul, mul_assoc]
    simp only [chord, ContinuousMap.coe_mk, ofReal_mul, mul_assoc] at hs
    refine hs.congr_fun fun m => ?_
    have he := gram w x m ((2/π * spectrum m : ℝ) : ℂ)
    simpa only [M, ofReal_mul, mul_assoc] using he.symm
  refine hasSum_le (fun m => ?_) h hasSum_zero
  by_cases hm : m = 0
  · simp [hm, spectrum_zero]
  by_cases h1 : m = 1
  · simp only [h1, M, hx, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, mul_zero, le_refl]
  by_cases h2 : m = -1
  · have he : M m = 0 := by
      rw [h2]
      simpa only [M, fourier_neg, map_sum, map_mul, conj_ofReal, map_zero] using congrArg conj hx
    rw [he,norm_zero]
    simp
  exact mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (by positivity) (spectrum_negative m hm h1 h2).le)
    (sq_nonneg _)

/-- Lemma 3 in the equivalent unit-phase formulation. Complex numbers are
planar vectors, with phases u = exp(2iθ) in the kernel. -/
theorem determinant_inequality (z : Fin r → ℂ) :
    ∃ u : Fin r → ℂ, (∀ i, ‖u i‖ = 1) ∧
      (∑ i, ∑ j, |area (z i) (z j)| * kernel (u i) (u j)) ≤
        -beta * ∑ i, ∑ j, |area (z i) (z j)| := by
  obtain ⟨v,hv,hm⟩ := balanced z
  choose x hx using fun i => represent _ (norm_phase (v i))
  refine ⟨fun i => phase (v i), fun i => norm_phase _, ?_⟩
  have h := nonpositive (fun i => ‖v i‖) x (by simp only [hx]; exact hm)
  simp only [char_sub, hx, area_phase, hv, mul_add, sum_add_distrib, ← sum_mul] at h
  linarith

end IncidenceBoundAbovePseudolineArrangements.Harmonic
