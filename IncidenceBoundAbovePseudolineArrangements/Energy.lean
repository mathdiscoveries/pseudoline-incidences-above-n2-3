/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith

/-!
# Harmonic energy at one vertex

The coefficients are the weights of the six harmonics multiplied by a
million. The zero third weight is omitted. Rotation reduces the local
inequality to the case where the product of the points is one.
-/

@[expose] public section
noncomputable section
namespace IncidenceBoundAbovePseudolineArrangements.Harmonic
open Complex Finset
open scoped ComplexConjugate

/-- Scaled weighted sum of the squared moduli of the power sums P. -/
def energy (P : ℕ → ℂ) : ℝ :=
  997480*‖P 1‖^2 + 33453*‖P 2‖^2 + 7875*‖P 4‖^2 + 2520*‖P 5‖^2 + 21672*‖P 6‖^2

theorem energy_nonneg (P : ℕ → ℂ) : 0 ≤ energy P := by unfold energy; positivity

variable {r : ℕ}

/-- Power sums on a labelled tuple, allowing repeated points. -/
def powers (z : Fin r → ℂ) (k : ℕ) : ℂ := ∑ i, z i ^ k

theorem unit_conj {x : ℂ} (hx : ‖x‖ = 1) : x * conj x = 1 := by
  rw [mul_conj, normSq_eq_norm_sq, hx]
  norm_num

theorem rotate (z : Fin r → ℂ) (hr : 0 < r) (hz : ∀ i, ‖z i‖ = 1) :
    ∃ w : Fin r → ℂ, (∀ i, ‖w i‖ = 1) ∧ (∏ i, w i) = 1 ∧ energy (powers w) = energy (powers z) := by
  have hu : ‖∏ i, z i‖ = 1 := by simp [norm_prod, hz]
  obtain ⟨u, he⟩ := IsAlgClosed.exists_pow_nat_eq (conj (∏ i, z i)) hr
  have hn : ‖u‖ = 1 := by
    apply (pow_left_inj₀ (norm_nonneg _) zero_le_one hr.ne').mp
    rw [← norm_pow, he, norm_conj, hu, one_pow]
  let w := fun i => u * z i
  have hw (k : ℕ) : ‖powers w k‖ = ‖powers z k‖ := by
    simp only [powers, w, mul_pow, ← mul_sum, norm_mul, norm_pow, hn, one_pow, one_mul]
  refine ⟨w, fun i => by rw [show w i = u * z i from rfl, norm_mul, hn, hz, one_mul], ?_, ?_⟩
  · simp only [w, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, he]
    rw [mul_comm, unit_conj hu]
  · simp only [energy, hw]

theorem cast_square (z : ℂ) : ((‖z‖^2 : ℝ) : ℂ) = z * conj z := by
  rw [mul_conj, normSq_eq_norm_sq]

theorem cast_real (z : ℂ) : (z.re : ℂ) = (z + conj z) / 2 := by
  rw [add_conj, ofReal_mul, ofReal_ofNat]
  ring

end IncidenceBoundAbovePseudolineArrangements.Harmonic
