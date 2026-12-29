/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import IncidenceBoundAbovePseudolineArrangements.Energy
public import Mathlib.Tactic.FieldSimp

/-!
# Balancing planar vectors

Identify the plane with ℂ and minimize total length on the closed set of
tuples having prescribed pairwise determinants. A perturbation by a multiple
of complex conjugation detects the first moment of the doubled directions.
-/

@[expose] public section
noncomputable section
namespace IncidenceBoundAbovePseudolineArrangements.Harmonic
open Complex Finset
open scoped ComplexConjugate

/-- Signed area of the two column vectors. -/
def area (x y : ℂ) : ℝ := x.re*y.im - x.im*y.re

/-- Doubled direction, with phase one at the zero vector. -/
def phase (x : ℂ) : ℂ := if x = 0 then 1 else x^2 / (‖x‖ : ℂ)^2

theorem norm_phase (x : ℂ) : ‖phase x‖ = 1 := by
  unfold phase
  split
  · exact norm_one
  · rename_i h
    rw [norm_div, norm_pow, norm_pow, norm_real, Real.norm_of_nonneg (norm_nonneg _),
      div_self (by positivity)]

theorem phase_mul (x : ℂ) : (‖x‖^2 : ℝ) * phase x = x^2 := by
  by_cases h : x = 0
  · simp [h]
  rw [phase, ite_eq_right h, ofReal_pow]
  exact mul_div_cancel₀ _ (pow_ne_zero 2 (ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h)))

variable {r : ℕ}

private theorem minimize (z : Fin r → ℂ) :
    ∃ w : Fin r → ℂ, (∀ i j, area (w i) (w j) = area (z i) (z j)) ∧
      ∀ v : Fin r → ℂ, (∀ i j, area (v i) (v j) = area (z i) (z j)) →
        ∑ i, ‖w i‖ ≤ ∑ i, ‖v i‖ := by
  let S := {v : Fin r → ℂ | ∀ i j, area (v i) (v j) = area (z i) (z j)}
  let f (v : Fin r → ℂ) := ∑ i, ‖v i‖
  have hs : IsClosed S := by
    unfold S
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun j =>
      isClosed_eq (by unfold area; fun_prop) continuous_const
  have hc : IsCompact (Set.univ.pi (fun _ : Fin r => Metric.closedBall (0 : ℂ) (f z))) :=
    isCompact_univ_pi fun _ => isCompact_closedBall _ _
  have hsub (v : Fin r → ℂ) (hv : f v ≤ f z) :
      v ∈ Set.univ.pi (fun _ : Fin r => Metric.closedBall (0 : ℂ) (f z)) := by
    intro i _
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (single_le_sum (f := fun j => ‖v j‖) (fun _ _ => norm_nonneg _) (mem_univ i)).trans hv
  have hz : z ∈ S := fun _ _ => rfl
  obtain ⟨w, hw, hmin⟩ := (hc.inter_right hs).exists_isMinOn
    ⟨z, hsub z le_rfl, hz⟩ (show ContinuousOn f _ from (by unfold f; fun_prop : Continuous f).continuousOn)
  refine ⟨w, hw.2, fun v hv => ?_⟩
  rcases le_total (f v) (f z) with h | h
  · exact hmin ⟨hsub v h, hv⟩
  · exact (hmin (a := z) ⟨hsub z le_rfl,hz⟩).trans h

private theorem perturb_area (x y u : ℂ) :
    area (x - u * conj x) (y - u * conj y) = (1-‖u‖^2)*area x y := by
  simp only [area, sub_re, sub_im, mul_re, mul_im, conj_im, conj_re,
    ← normSq_eq_norm_sq, normSq_apply]
  ring

private theorem perturb_length (x u : ℂ) :
    ‖x - u * conj x‖ ≤ (1+‖u‖^2/2)*‖x‖ - (((‖x‖ : ℂ) * phase x) * conj u).re := by
  by_cases h : x = 0
  · simp [h]
  have hh : 0 < ‖x‖ := norm_pos_iff.mpr h
  have he : ‖x - u * conj x‖^2 = ‖x‖^2 + ‖u‖^2*‖x‖^2 -
      2 * ‖x‖ * (((‖x‖ : ℂ) * phase x) * conj u).re := by
    have ha : x * conj (u * conj x) =
        (‖x‖ : ℂ) * (((‖x‖ : ℂ) * phase x) * conj u) := by
      rw [map_mul, conj_conj]
      calc
        _ = x^2 * conj u := by ring
        _ = _ := by rw [← phase_mul x, ofReal_pow]; ring
    rw [← normSq_eq_norm_sq, normSq_sub, normSq_eq_norm_sq, normSq_eq_norm_sq, norm_mul,
      norm_conj, mul_pow, ha, mul_re (‖x‖ : ℂ), ofReal_re, ofReal_im]
    ring
  apply le_of_mul_le_mul_left _ hh
  linarith only [he, sq_nonneg (‖x - u*conj x‖ - ‖x‖)]

private theorem perturb_lower (z w : Fin r → ℂ)
    (hw : ∀ i j, area (w i) (w j) = area (z i) (z j))
    (hmin : ∀ v : Fin r → ℂ, (∀ i j, area (v i) (v j) = area (z i) (z j)) →
      ∑ i, ‖w i‖ ≤ ∑ i, ‖v i‖) (u : ℂ) :
    (1-‖u‖^2) * ∑ i, ‖w i‖ ≤ ∑ i, ‖w i - u * conj (w i)‖ := by
  by_cases h : 0 < 1-‖u‖^2
  · let d := Real.sqrt (1-‖u‖^2)
    have hd : 0 < d := Real.sqrt_pos.mpr h
    have he : d^2 = 1-‖u‖^2 := Real.sq_sqrt h.le
    have hl : 1-‖u‖^2 ≤ d := by nlinarith [sq_nonneg ‖u‖]
    let v (i : Fin r) := (d : ℂ)⁻¹ * (w i - u * conj (w i))
    have hv : ∀ i j, area (v i) (v j) = area (z i) (z j) := by
      intro i j
      have hs (a b : ℂ) : area ((d : ℂ)⁻¹ * a) ((d : ℂ)⁻¹ * b) = area a b / d^2 := by
        rw [← ofReal_inv]
        simp only [area, mul_re, mul_im, ofReal_re, ofReal_im]
        field_simp
        ring
      unfold v
      rw [hs, perturb_area, hw, he, mul_div_cancel_left₀ _ h.ne']
    have hm := hmin v hv
    simp only [v, norm_mul, norm_inv, norm_real, Real.norm_of_nonneg hd.le, ← mul_sum] at hm
    exact (mul_le_mul_of_nonneg_right hl (sum_nonneg fun _ _ => norm_nonneg _)).trans
      ((le_inv_mul_iff₀ hd).mp hm)
  · exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt h)
      (sum_nonneg fun _ _ => norm_nonneg _)).trans (sum_nonneg fun _ _ => norm_nonneg _)

/-- Normalization for the determinant inequality, including nonspanning families. -/
theorem balanced (z : Fin r → ℂ) :
    ∃ w : Fin r → ℂ, (∀ i j, area (w i) (w j) = area (z i) (z j)) ∧
      ∑ i, (‖w i‖ : ℂ) * phase (w i) = 0 := by
  obtain ⟨w,hw,hmin⟩ := minimize z
  refine ⟨w,hw,?_⟩
  let B := ∑ i, (‖w i‖ : ℂ) * phase (w i)
  let W := ∑ i, ‖w i‖
  have hW : 0 ≤ W := sum_nonneg fun _ _ => norm_nonneg _
  let t := (2*(W+1))⁻¹
  have ht : 0 < t := by unfold t; positivity
  have he : t*(2*(W+1)) = 1 := inv_mul_cancel₀ (by positivity)
  let u := (t : ℂ)*B
  have hp := (perturb_lower z w hw hmin u).trans
    (sum_le_sum fun i _ => perturb_length (w i) u)
  rw [sum_sub_distrib, ← mul_sum, ← re_sum, ← sum_mul] at hp
  change (1-‖u‖^2)*W ≤ (1+‖u‖^2/2)*W - (B*conj u).re at hp
  have hb : (B*conj u).re = t*‖B‖^2 := by
    rw [show B * conj u = (t : ℂ) * (B*conj B) by unfold u; rw [map_mul, conj_ofReal]; ring,
      mul_conj, ← ofReal_mul, ofReal_re, normSq_eq_norm_sq]
  rw [hb, show ‖u‖ = t*‖B‖ by
    unfold u; rw [norm_mul, norm_real, Real.norm_of_nonneg ht.le]] at hp
  change B = 0
  by_contra hB
  have hpos : 0 < t^2*‖B‖^2 := by positivity
  linarith only [hp, congrArg (fun x => x*(t*‖B‖^2)) he, hpos,
    mul_nonneg hpos.le hW]

end IncidenceBoundAbovePseudolineArrangements.Harmonic
