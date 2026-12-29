/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import IncidenceBoundAbovePseudolineArrangements.Small
public import IncidenceBoundAbovePseudolineArrangements.Medium

/-!
# Local inequality for an arbitrary crossing

The phase of a line is the unit complex number of argument twice its angle.
The kernel sums over ordered pairs of different labels, even when the phases
of several labels agree.
-/

@[expose] public section
noncomputable section
namespace IncidenceBoundAbovePseudolineArrangements.Harmonic
open Complex Finset
open scoped ComplexConjugate

variable {r : ℕ}

/-- Lemma 2 in the normalization in which the weights are integers. -/
theorem local_energy (hr : 2 ≤ r) (z : Fin r → ℂ) (hz : ∀ i, ‖z i‖ = 1) :
    63000 * (6 - (r : ℝ)) ≤ energy (powers z) := by
  by_cases h : 6 ≤ r
  · have h' : (6 : ℝ) ≤ r := by exact_mod_cast h
    linarith [energy_nonneg (powers z)]
  obtain ⟨w, hw, hp, he⟩ := rotate z (by omega) hz
  rw [← he]
  have hcases : r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 := by omega
  rcases hcases with rfl | rfl | rfl | rfl
  · norm_num
    have hP (k : ℕ) : powers w k = w 0^k + w 1^k := by
      norm_num [powers, Fin.sum_univ_succ]
    exact (pair_energy (powers w) (w 0) (w 1)
      (hw 0) (hw 1) hP).1
  · norm_num
    have hP (k : ℕ) : powers w k = w 0^k + w 1^k + w 2^k := by
      norm_num [powers, Fin.sum_univ_succ]
      ring
    have hprod : w 0*w 1*w 2 = 1 := by
      simpa [Fin.prod_univ_succ, mul_assoc] using hp
    exact triple_energy (powers w) (w 0) (w 1) (w 2)
      (hw 0) (hw 1) (hw 2) hprod hP
  · norm_num
    have hP (k : ℕ) : powers w k = w 0^k + w 1^k + w 2^k + w 3^k := by
      norm_num [powers, Fin.sum_univ_succ]
      ring
    have hprod : w 0*w 1*w 2*w 3 = 1 := by
      simpa [Fin.prod_univ_succ, mul_assoc] using hp
    have heq := newton4 (powers w) (w 0) (w 1) (w 2) (w 3)
      (hw 0) (hw 1) (hw 2) (hw 3) hprod hP
    exact quad_energy _ _ heq.1 heq.2.1 heq.2.2
  · norm_num
    have hP (k : ℕ) : powers w k = w 0^k + w 1^k + w 2^k + w 3^k + w 4^k := by
      norm_num [powers, Fin.sum_univ_succ]
      ring
    have hprod : w 0*w 1*w 2*w 3*w 4 = 1 := by
      simpa [Fin.prod_univ_succ, mul_assoc] using hp
    have heq := newton5 (powers w) (w 0) (w 1) (w 2) (w 3) (w 4)
      (hw 0) (hw 1) (hw 2) (hw 3) (hw 4) hprod hP
    exact quint_energy _ _ heq.1 heq.2

/-- F of the angle difference in complex phase coordinates. -/
def kernel (u v : ℂ) : ℝ :=
  (997480*(u * conj v).re + 33453*((u * conj v)^2).re +
    7875*((u * conj v)^4).re + 2520*((u * conj v)^5).re +
      21672*((u * conj v)^6).re) / 1000000

theorem kernel_self {u : ℂ} (hu : ‖u‖ = 1) : kernel u u = 1063/1000 := by
  norm_num [kernel, unit_conj hu]

theorem phase_sum (z : Fin r → ℂ) (k : ℕ) :
    (∑ i, ∑ j, ((z i * conj (z j))^k).re) = ‖powers z k‖^2 := by
  simp only [← re_sum, mul_pow, ← map_pow, ← mul_sum, ← sum_mul, ← map_sum]
  rw [mul_conj, ofReal_re, normSq_eq_norm_sq]
  rfl

theorem kernel_sum (z : Fin r → ℂ) :
    (∑ i, ∑ j, kernel (z i) (z j)) = energy (powers z) / 1000000 := by
  have h1 := phase_sum z 1
  simp only [pow_one] at h1
  simp only [kernel, div_eq_mul_inv, sum_add_distrib, ← sum_mul, ← mul_sum, phase_sum, h1, energy]

/-- Equation (4.1) in complex coordinates, including the Melchior term. -/
theorem local_inequality (hr : 2 ≤ r) (z : Fin r → ℂ) (hz : ∀ i, ‖z i‖ = 1) :
    2 * (63/1000 : ℝ) * (3 - r) ≤
      r + ∑ p ∈ (univ : Finset (Fin r)).offDiag, kernel (z p.1) (z p.2) := by
  have he := sum_union (disjoint_diag_offDiag (univ : Finset (Fin r)))
    (f := fun p => kernel (z p.1) (z p.2))
  rw [diag_union_offDiag, sum_diag, sum_product] at he
  simp only [kernel_self (hz _), sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    kernel_sum] at he
  linarith only [he, local_energy hr z hz]

end IncidenceBoundAbovePseudolineArrangements.Harmonic
