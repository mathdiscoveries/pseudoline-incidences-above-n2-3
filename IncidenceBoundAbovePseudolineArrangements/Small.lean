/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import IncidenceBoundAbovePseudolineArrangements.Certificates
public import IncidenceBoundAbovePseudolineArrangements.Newton

/-!
# Two and three unit points

The double case uses the real parts of powers of the relative phase.
For triples of product one, the squared moduli reduce to a cubic in
the real part of the cube of the first power sum.
-/

public section
namespace IncidenceBoundAbovePseudolineArrangements.Harmonic
open Complex
open scoped ComplexConjugate

private theorem recurrence (z : ℂ) (h : ‖z‖ = 1) (k : ℕ) :
    (z^(k+2)).re = 2*z.re*(z^(k+1)).re - (z^k).re := by
  have he : z^(k+2) = (2*z.re : ℝ) * z^(k+1) - z^k := by
    rw [← add_conj, pow_succ, pow_succ]
    linear_combination -z^k * unit_conj h
  rw [he, sub_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]

theorem pair_energy (P : ℕ → ℂ) (a b : ℂ) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hP : ∀ k, P k = a^k + b^k) :
    252000 ≤ energy P ∧ (energy P = 252000 ↔ (a * conj b).re = -1) := by
  let z := a * conj b
  have hz : ‖z‖ = 1 := by simp [z, ha, hb]
  have he (k : ℕ) : ‖P k‖^2 = 2 + 2*(z^k).re := by
    rw [hP, ← normSq_eq_norm_sq, normSq_add, normSq_eq_norm_sq, normSq_eq_norm_sq,
      norm_pow, norm_pow, ha, hb, map_pow]
    simp [z, mul_pow]
    ring
  have hy := abs_le.mp ((abs_re_le_norm z).trans_eq hz)
  have hq := doubleQ_pos _ hy.1 hy.2
  have heq : energy P - 252000 = (1+z.re) * doubleQ z.re := by
    unfold energy doubleQ
    rw [he,he,he,he,he,recurrence z hz 4,recurrence z hz 3,recurrence z hz 2,
      recurrence z hz 1,recurrence z hz 0, pow_one, pow_zero, one_re]
    ring
  constructor
  · exact sub_nonneg.mp (heq.symm ▸ mul_nonneg (by linarith : 0 ≤ 1+z.re) hq.le)
  · rw [← sub_eq_zero, heq, mul_eq_zero, or_iff_left hq.ne']
    change 1 + z.re = 0 ↔ z.re = -1
    constructor <;> intro h <;> linarith

set_option maxHeartbeats 1500000 in
theorem triple_energy (P : ℕ → ℂ) (a b c : ℂ)
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1)
    (hp : a*b*c = 1) (hP : ∀ k, P k = a^k + b^k + c^k) :
    189000 ≤ energy P := by
  by_cases h : 11/25 ≤ ‖P 1‖
  · unfold energy
    nlinarith [sq_nonneg ‖P 2‖, sq_nonneg ‖P 4‖, sq_nonneg ‖P 5‖, sq_nonneg ‖P 6‖]
  obtain ⟨h₂, h₄, h₅, h₆⟩ := newton3 P a b c ha hb hc hp hP
  have heq : energy P - 189000 = cubic (‖P 1‖^2) ((P 1)^3).re := by
    apply ofReal_injective
    unfold energy cubic
    rw [h₂,h₄,h₅,h₆]
    have hs (z : ℂ) : (‖z‖ : ℂ)^2 = z*conj z := by rw [← ofReal_pow, cast_square]
    push_cast
    simp only [hs, cast_real, map_add, map_sub, map_mul, map_pow, map_ofNat, conj_conj]
    ring
  apply sub_nonneg.mp
  rw [heq]
  exact (cubic_pos _ _ (norm_nonneg _) (le_of_not_ge h)
    (by rw [← norm_pow]; exact abs_re_le_norm _)).le

end IncidenceBoundAbovePseudolineArrangements.Harmonic
