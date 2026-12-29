/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import IncidenceBoundAbovePseudolineArrangements.Newton

/-!
# The fourth and fifth multiplicities

Tangent lines to the square function at −4 and 5 reduce the two highest
power sums needed here to their real parts. Retaining the mixed term from
the second power sum gives the required cancellation.
-/

public section
namespace IncidenceBoundAbovePseudolineArrangements.Harmonic
open Complex
open scoped ComplexConjugate

private theorem cast_norm (z : ℂ) : (‖z‖ : ℂ)^2 = z*conj z := by rw [← ofReal_pow, cast_square]

private theorem second (p q : ℂ) :
    ‖p^2 - 2*q‖^2 = ‖p‖^4 + 4*‖q‖^2 - 4*(p^2*conj q).re := by
  rw [show (4 : ℕ) = 2*2 by decide, pow_mul]
  apply ofReal_injective
  push_cast
  simp only [cast_norm, cast_real, map_sub, map_mul, map_pow, map_ofNat, conj_conj]
  ring

private theorem q_bound (p q : ℂ) : 2 * ‖q‖ ≤ ‖p‖^2 + ‖p^2 - 2*q‖ := by
  have h := norm_sub_le (p^2) (p^2 - 2*q)
  rw [sub_sub_cancel, norm_mul, norm_pow] at h
  simpa using h

private theorem fourth (p q : ℂ) (hq : conj q = q) :
    (p^4 - 4*p^2*q + 2*q^2 + 4*p*conj p - 4).re =
      (p^4).re - 4*(p^2*conj q).re + 2*‖q‖^2 + 4*‖p‖^2 - 4 := by
  apply ofReal_injective
  push_cast
  simp only [cast_norm, cast_real, map_add, map_sub, map_mul, map_pow, map_ofNat, conj_conj, hq]
  ring

private theorem fifth (p q : ℂ) :
    (p^5 - 5*p^3*q + 5*p*q^2 + 5*p^2*conj q - 5*q*conj q - 5*p*conj p + 5).re =
      (p^5).re - 5*(p^3*q).re + 5*(p*q^2).re + 5*(p^2*conj q).re -
      5*‖q‖^2 - 5*‖p‖^2 + 5 := by
  apply ofReal_injective
  push_cast
  simp only [cast_norm, cast_real, map_add, map_sub, map_mul, map_pow, map_ofNat, conj_conj]
  ring

private theorem tangent (z : ℂ) (a : ℝ) : 2*a*z.re - a^2 ≤ ‖z‖^2 := by
  have h : z.re^2 ≤ ‖z‖^2 := sq_le_sq.mpr ((abs_re_le_norm z).trans (le_abs_self _))
  linarith [sq_nonneg (z.re-a)]

theorem quad_energy (P : ℕ → ℂ) (q : ℂ)
    (h₂ : P 2 = P 1 ^ 2 - 2*q)
    (h₄ : P 4 = P 1 ^ 4 - 4*P 1^2*q + 2*q^2 + 4*P 1*conj (P 1) - 4)
    (hc : conj q = q) : 126000 ≤ energy P := by
  unfold energy
  have ht := q_bound (P 1) q
  rw [← h₂] at ht
  by_cases hx : 13/100 ≤ ‖P 1‖^2
  · linarith only [hx, sq_nonneg ‖P 2‖, sq_nonneg ‖P 4‖, sq_nonneg ‖P 5‖, sq_nonneg ‖P 6‖]
  by_cases hy : 2 ≤ ‖P 2‖
  · nlinarith only [hy, sq_nonneg ‖P 1‖, sq_nonneg ‖P 4‖, sq_nonneg ‖P 5‖, sq_nonneg ‖P 6‖]
  have hq : ‖q‖ ≤ 6 := by linarith
  have hs := second (P 1) q
  rw [← h₂] at hs
  have hf := fourth (P 1) q hc
  rw [← h₄] at hf
  have hu := re_le_norm (P 1^4)
  rw [norm_pow] at hu
  have hl := (abs_le.mp (abs_re_le_norm (P 1^2*conj q))).1
  rw [norm_mul, norm_pow, norm_conj] at hl
  linarith only [hs, hf, tangent (P 4) (-4), hu, hl, sq_nonneg ‖P 1‖, sq_nonneg ‖q‖,
    mul_le_mul_of_nonneg_left hq (sq_nonneg ‖P 1‖),
    mul_le_mul_of_nonneg_left (le_of_not_ge hx) (sq_nonneg ‖P 1‖),
    sq_nonneg ‖P 5‖, sq_nonneg ‖P 6‖]

private theorem residual (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hr : x ≤ 13/50) (hw : y ≤ 3/4) :
    0 ≤ 871480*x^2 - 7812*x^2*y - 126000*x^3*y - 25200*x^5 +
      7812*y^2 - 126000*x*y^2 := by
  have hb : 800000 ≤ 871480 - 7812*y - 126000*x*y - 25200*x^3 := by
    have hm : x*y ≤ 13/50 * (3/4 : ℝ) := by gcongr
    have hp : x^3 ≤ (13/50 : ℝ)^3 := by gcongr
    linarith
  have hq : y^4 ≤ y^2 := by
    rw [show (4 : ℕ) = 2*2 by decide, pow_mul, sq (y^2)]
    exact mul_le_of_le_one_right (sq_nonneg _) (by nlinarith)
  linarith only [mul_le_mul_of_nonneg_right hb (sq_nonneg x), hq, sq_nonneg y,
    sq_nonneg (800*x-63*y^2)]

set_option maxHeartbeats 600000 in
theorem quint_energy (P : ℕ → ℂ) (q : ℂ)
    (h₂ : P 2 = P 1^2 - 2*q)
    (h₅ : P 5 = P 1^5 - 5*P 1^3*q + 5*P 1*q^2 + 5*P 1^2*conj q -
      5*q*conj q - 5*P 1*conj (P 1) + 5) : 63000 ≤ energy P := by
  unfold energy
  by_cases hx : 13/50 ≤ ‖P 1‖
  · nlinarith only [hx, sq_nonneg ‖P 2‖, sq_nonneg ‖P 4‖, sq_nonneg ‖P 5‖, sq_nonneg ‖P 6‖]
  by_cases hy : 7/5 ≤ ‖P 2‖
  · nlinarith only [hy, sq_nonneg ‖P 1‖, sq_nonneg ‖P 4‖, sq_nonneg ‖P 5‖, sq_nonneg ‖P 6‖]
  have ht := q_bound (P 1) q
  rw [← h₂] at ht
  have hq : ‖q‖ ≤ 3/4 := by nlinarith [norm_nonneg (P 1)]
  have hs := second (P 1) q
  rw [← h₂] at hs
  have hf := fifth (P 1) q
  rw [← h₅] at hf
  have h1 := (abs_le.mp (abs_re_le_norm (P 1^5))).1
  have h2 := re_le_norm (P 1^3*q)
  have h3 := (abs_le.mp (abs_re_le_norm (P 1*q^2))).1
  have h4 := re_le_norm (P 1^2*conj q)
  rw [norm_pow] at h1
  rw [norm_mul, norm_pow] at h2 h3 h4
  rw [norm_conj] at h4
  have hr := residual _ _ (norm_nonneg (P 1)) (norm_nonneg q) (le_of_not_ge hx) hq
  linarith only [hs, hf, h1,h2,h3,h4, hr, tangent (P 5) 5,
    sq_nonneg ‖P 4‖, sq_nonneg ‖P 6‖, show 0 ≤ ‖P 1‖^4 by positivity]

end IncidenceBoundAbovePseudolineArrangements.Harmonic
