/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import IncidenceBoundAbovePseudolineArrangements.Definitions
public import IncidenceBoundAbovePseudolineArrangements.Wiring.Lines

/-! # Coordinate changes for the topological wiring construction

Reassociate homogeneous coordinates and parametrize the projective line by a
half turn. This puts the given curves into the loop model of the wiring proof.
-/

public section
noncomputable section
namespace IncidenceBoundAbovePseudolineArrangements
open Topology Projectivization
open PseudolineNOver3LowerBou (RP2)

private abbrev Triple := (ℝ × ℝ) × ℝ

private def vec : Triple ≃ₗ[ℝ] (Fin 3 → ℝ) where
  toFun v := ![v.1.1, v.1.2, v.2]
  invFun v := ((v 0,v 1),v 2)
  left_inv _ := rfl
  right_inv v := by ext i; fin_cases i <;> rfl
  map_add' v w := by ext i; fin_cases i <;> rfl
  map_smul' c v := by ext i; fin_cases i <;> rfl

/-- Product and function coordinates on the projective plane. -/
def coords : Plane ≃ₜ RP2 where
  toFun := Projectivization.map vec.toLinearMap vec.injective
  invFun := Projectivization.map vec.symm.toLinearMap vec.symm.injective
  left_inv p := by
    induction p using Quotient.inductionOn with
    | _ v => rfl
  right_inv p := by
    obtain ⟨v,hv,rfl⟩ := PseudolineNOver3LowerBou.exists_represents p
    rw [map_mk, map_mk]
    exact (mk_eq_mk_iff' ℝ _ _ _ _).mpr ⟨1, by simp⟩
  continuous_toFun := by
    apply (isQuotientMap_quotient_mk' (s := projectivizationSetoid ℝ Triple)).continuous_iff.mpr
    apply PseudolineNOver3LowerBou.continuous_point
      (f := fun v : {v : Triple // v ≠ 0} => vec v.val)
    apply continuous_pi
    intro i
    change Continuous (fun v : {v : Triple // v ≠ 0} => ![v.val.1.1,v.val.1.2,v.val.2] i)
    fin_cases i <;> simp <;> fun_prop
  continuous_invFun := by
    apply PseudolineNOver3LowerBou.isQuotientMap_mk.continuous_iff.mpr
    let f : {v : Fin 3 → ℝ // v ≠ 0} → {v : Triple // v ≠ 0} :=
      fun v => ⟨vec.symm v.val, (map_zero vec.symm) ▸ vec.symm.injective.ne v.property⟩
    change Continuous (Quotient.mk' (s := projectivizationSetoid ℝ Triple) ∘ f)
    apply (continuous_quotient_mk' (s := projectivizationSetoid ℝ Triple)).comp
    unfold f
    apply Continuous.subtype_mk
    change Continuous (fun v : {v : Fin 3 → ℝ // v ≠ 0} => ((v.val 0,v.val 1),v.val 2))
    exact (((continuous_apply 0).comp continuous_subtype_val).prodMk
      ((continuous_apply 1).comp continuous_subtype_val)).prodMk
        ((continuous_apply 2).comp continuous_subtype_val)

private theorem trig (t : ℝ) : (Real.cos t, Real.sin t) ≠ (0 : ℝ × ℝ) := by
  intro h
  have a : Real.cos t = 0 := congrArg Prod.fst h
  have b : Real.sin t = 0 := congrArg Prod.snd h
  simpa [a,b] using Real.sin_sq_add_cos_sq t

private def turn (x : ℝ) : ParameterCircle := mk ℝ _ (trig (Real.pi * x))

private theorem turn_inj : Set.InjOn turn (Set.Ico 0 1) := by
  rintro x ⟨hx0, hx1⟩ y ⟨hy0, hy1⟩ h
  obtain ⟨c,hc⟩ := (mk_eq_mk_iff' ℝ _ _ (trig (Real.pi*x)) (trig (Real.pi*y))).mp h
  have e1 : Real.cos (Real.pi*x) = c * Real.cos (Real.pi*y) := congrArg Prod.fst hc.symm
  have e2 : Real.sin (Real.pi*x) = c * Real.sin (Real.pi*y) := congrArg Prod.snd hc.symm
  have h0 : Real.sin (Real.pi * x - Real.pi * y) = 0 := by
    rw [Real.sin_sub, e1, e2]; ring
  have hpi := Real.pi_pos
  have h3 := (Real.sin_eq_zero_iff_of_lt_of_lt (by nlinarith) (by nlinarith)).1 h0
  have h4 := (mul_eq_zero.1 (show Real.pi * (x - y) = 0 by linarith)).resolve_left hpi.ne'
  linarith

private theorem turn_onto (p : ParameterCircle) : ∃ x ∈ Set.Icc (0 : ℝ) 1, turn x = p := by
  induction p using Quotient.inductionOn with
  | _ v =>
    let z : ℂ := ⟨v.val.1,v.val.2⟩
    have hz : z ≠ 0 := fun h => v.property (Prod.ext (congrArg Complex.re h) (congrArg Complex.im h))
    have c1 : ‖z‖ * Real.cos z.arg = v.val.1 := Complex.norm_mul_cos_arg _
    have c2 : ‖z‖ * Real.sin z.arg = v.val.2 := Complex.norm_mul_sin_arg _
    have hr := norm_ne_zero_iff.2 hz
    have hle := Complex.arg_le_pi z
    have hlt := Complex.neg_pi_lt_arg z
    generalize ‖z‖ = r at c1 c2 hr
    generalize z.arg = θ at c1 c2 hle hlt
    have hpi := Real.pi_pos
    have k1 : Real.cos θ = r⁻¹ * v.val.1 := by rw [← c1]; field_simp
    have k2 : Real.sin θ = r⁻¹ * v.val.2 := by rw [← c2]; field_simp
    rcases le_or_gt 0 θ with h | h
    · refine ⟨θ / Real.pi, ⟨by positivity, (div_le_one hpi).2 hle⟩, ?_⟩
      refine (mk_eq_mk_iff' ℝ _ _ (trig _) v.property).mpr ⟨r⁻¹, ?_⟩
      have e : Real.pi * (θ / Real.pi) = θ := by field_simp
      exact Prod.ext (by simp [e,k1]) (by simp [e,k2])
    · refine ⟨(θ + Real.pi) / Real.pi, ⟨div_nonneg (by linarith) hpi.le,
        (div_le_one hpi).2 (by linarith)⟩, ?_⟩
      refine (mk_eq_mk_iff' ℝ _ _ (trig _) v.property).mpr ⟨-r⁻¹, ?_⟩
      have e : Real.pi * ((θ + Real.pi) / Real.pi) = θ + Real.pi := by field_simp
      exact Prod.ext (by simp [e,Real.cos_add_pi,k1]) (by simp [e,Real.sin_add_pi,k2])

theorem to_loop {L : Set Plane} (h : IsPseudoline L) :
    PseudolineNOver3LowerBou.IsPseudoline (coords.symm ⁻¹' L) := by
  obtain ⟨⟨f,hf,hi,rfl⟩,hc⟩ := h
  have ht : Continuous turn := by
    let g : ℝ → {v : ℝ × ℝ // v ≠ 0} := fun x => ⟨_,trig (Real.pi*x)⟩
    change Continuous (Quotient.mk' (s := projectivizationSetoid ℝ (ℝ × ℝ)) ∘ g)
    apply (continuous_quotient_mk' (s := projectivizationSetoid ℝ (ℝ × ℝ))).comp
    unfold g
    apply Continuous.subtype_mk
    fun_prop
  have he : turn 0 = turn 1 := by
    refine (mk_eq_mk_iff' ℝ _ _ (trig _) (trig _)).mpr ⟨-1, ?_⟩
    ext <;> simp
  refine ⟨⟨coords ∘ f ∘ turn, (coords.continuous.comp (hf.comp ht)).continuousOn,
    by simp [he], (coords.injective.comp hi).injOn.comp turn_inj (Set.mapsTo_univ _ _), ?_⟩, ?_⟩
  · ext q
    constructor
    · rintro ⟨x, -, rfl⟩
      exact ⟨turn x, (coords.symm_apply_apply _).symm⟩
    · rintro ⟨x,hx⟩
      obtain ⟨t,ht,rfl⟩ := turn_onto x
      exact ⟨t,ht,by simp [hx]⟩
  · rw [← Set.preimage_compl, ← coords.image_eq_preimage_symm]
    exact hc.image _ coords.continuous.continuousOn

namespace PseudolineArrangement
variable {n : ℕ} (A : PseudolineArrangement n)

/-- The same curves in the coordinates used for constructing the line at infinity. -/
@[expose] def loops : PseudolineNOver3LowerBou.PseudolineArrangement n where
  curve i := coords.symm ⁻¹' A.line i
  isPseudoline i := to_loop (A.curve i)
  distinct := by
    intro i j h
    apply A.distinct
    exact Set.preimage_injective.mpr coords.symm.surjective h
  crossing i j hij := by
    obtain ⟨p,hp,f,hf,h0,hax⟩ := A.meet j i hij.symm
    refine ⟨coords p, ?_, ?_⟩
    · rw [← Set.preimage_inter, Set.inter_comm, hp]
      ext x
      exact coords.symm_apply_eq
    · let g := coords ∘ f
      have hg : IsOpenEmbedding g := coords.isOpenEmbedding.comp hf
      let e := hg.toOpenPartialHomeomorph g
      refine ⟨e.symm, ?_, ?_, ?_⟩
      · change coords p ∈ e.target
        rw [show e.target = Set.range g from hg.toOpenPartialHomeomorph_target _]
        exact ⟨(0,0), congrArg coords h0⟩
      · rw [← h0]
        exact hg.toOpenPartialHomeomorph_left_inv _
      · intro q hq
        have h : q ∈ Set.range g := (hg.toOpenPartialHomeomorph_target g) ▸
          (show q ∈ e.target from hq)
        obtain ⟨x,rfl⟩ := h
        rw [show e.symm (g x) = x from hg.toOpenPartialHomeomorph_left_inv _]
        simp only [Set.mem_preimage, g, Function.comp_apply, Homeomorph.symm_apply_apply]
        exact (hax x).symm

end PseudolineArrangement
end IncidenceBoundAbovePseudolineArrangements
