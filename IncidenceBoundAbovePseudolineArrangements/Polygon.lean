/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.Data.Finset.Sym
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! # Regular polygon test family of §8

Use homogeneous coordinates [w:t] with w complex and t real. The side with
unit normal z has equation Re(w conj z) = t. Reflection in axis a is
w ↦ a conj w. Both indices range over the mth roots of unity. The
unordered pairs of normals, with repeats, index the noncentral vertices.
-/

public section
namespace IncidenceBoundAbovePseudolineArrangements.Polygon
open Complex Finset Filter Topology
open scoped ComplexConjugate Classical
noncomputable section

variable {m : ℕ} [NeZero m]
abbrev Roots (m : ℕ) := rootsOfUnity m ℂ

def val (z : Roots m) : ℂ := z.val.val

omit [NeZero m] in
theorem inj : Function.Injective (val (m := m)) :=
  fun _ _ h => Subtype.ext (Units.ext h)

omit [NeZero m] in
theorem nz (z : Roots m) : val z ≠ 0 := z.val.ne_zero

theorem unit (z : Roots m) : val z * conj (val z) = 1 := by
  have h : ‖val z‖ = 1 := Complex.norm_eq_one_of_mem_rootsOfUnity z.property
  rw [mul_conj, normSq_eq_norm_sq, h]
  norm_num

def side (z : Roots m) (w : ℂ) (t : ℝ) : Prop :=
  w + val z ^ 2 * conj w = 2 * t * val z

def axis (a : Roots m) (w : ℂ) : Prop := w = val a * conj w

theorem tangent (z : Roots m) (w : ℂ) (t : ℝ) :
    side z w t ↔ (w * conj (val z)).re = t := by
  have e : (2:ℂ) * (↑(w * conj (val z)).re : ℂ) = w * conj (val z) + conj w * val z := by
    apply Complex.ext <;> simp <;> ring
  rw [← Complex.ofReal_inj, ← mul_right_inj' (by norm_num : (2:ℂ) ≠ 0), e,
    ← mul_left_inj' (nz z)]
  unfold side
  have h : (w * conj (val z) + conj w * val z) * val z = w + val z ^ 2 * conj w := by
    linear_combination w * unit z
  rw [h]

theorem exchange (z u : Roots m) {w : ℂ} {t : ℝ} (hz : side z w t) (hu : side u w t)
    (hne : z ≠ u) : axis (z*u) w := by
  change w = val z * val u * conj w
  apply mul_left_cancel₀ (sub_ne_zero.mpr (inj.ne hne))
  unfold side at *
  linear_combination val z * hu - val u * hz

theorem axis_unique {a b : Roots m} {w : ℂ} (hw : w ≠ 0) (ha : axis a w) (hb : axis b w) :
    a = b := inj (mul_right_cancel₀ (by simpa using hw : conj w ≠ 0) (ha.symm.trans hb))

theorem sides_on_axis (z u : Roots m) {w : ℂ} {t : ℝ}
    (hw : w ≠ 0) (ha : axis (z*u) w) (hz : side z w t) (v : Roots m) :
    side v w t ↔ v = z ∨ v = u := by
  have he : w = val z * val u * conj w := ha
  have hsum : (val z + val u) * conj w = 2 * t := by
    apply mul_right_cancel₀ (nz z)
    unfold side at hz
    linear_combination hz - he
  constructor
  · intro hv
    by_cases hvz : z = v
    · exact .inl hvz.symm
    · exact .inr (mul_left_cancel (axis_unique hw (exchange z v hz hv hvz) ha))
  · rintro (rfl|rfl)
    · exact hz
    · unfold side
      linear_combination he + val v * hsum

/-- Existence includes parallel sides and the diagonal pair. -/
theorem point (z u : Roots m) : ∃ w : ℂ, ∃ t : ℝ,
    w ≠ 0 ∧ axis (z*u) w ∧ ∀ v : Roots m, side v w t ↔ v = z ∨ v = u := by
  have hex (a : Roots m) : ∃ w, w ≠ 0 ∧ axis a w := by
    by_cases h : 1 + val a = 0
    · have he : val a = -1 := by linear_combination h
      exact ⟨I,I_ne_zero,by simp [axis,he]⟩
    · exact ⟨_,h,by simp [axis,mul_add,unit, add_comm]⟩
  obtain ⟨w,hw,ha⟩ := hex (z*u)
  exact ⟨w,_,hw,ha,sides_on_axis z u hw ha ((tangent z w _).mpr rfl)⟩

/-- On any specified side every axis gives one point up to real rescaling. -/
theorem unique (a z : Roots m) {w v : ℂ} {t s : ℝ} (hw : w ≠ 0) (hv : v ≠ 0)
    (ha : axis a w) (hb : axis a v) (ht : side z w t) (hs : side z v s) :
    ∃ r : ℝ, r ≠ 0 ∧ w = r * v ∧ t = r*s := by
  have he : conj (w / v) = w / v := by
    rw [map_div₀, div_eq_div_iff (by simpa using hv) hv]
    unfold axis at ha hb
    linear_combination conj w * hb - conj v * ha
  have hr : ((w / v).re : ℂ) = w / v := by
    apply Complex.ext
    · simp
    · have := congrArg Complex.im he
      simp only [conj_im, ofReal_im] at this ⊢
      linarith
  refine ⟨(w / v).re, fun h => (div_ne_zero hw hv) (by rw [← hr,h, ofReal_zero]), ?_, ?_⟩
  · rw [hr,div_mul_cancel₀ _ hv]
  · rw [← (tangent _ _ _).mp ht, ← (tangent _ _ _).mp hs]
    conv_lhs => rw [← div_mul_cancel₀ w hv, ← hr, mul_assoc]
    simp

omit [NeZero m] in
theorem side_axis (a z : Roots m) :
    ∃ u : Roots m, a = z*u ∧ (u = z ↔ a = z^2) := by
  refine ⟨z⁻¹*a, by simp, ?_⟩
  rw [inv_mul_eq_iff_eq_mul, sq]

theorem centre {w : ℂ} {a b : Roots m} (hab : a ≠ b) (ha : axis a w) (hb : axis b w) :
    w = 0 := by_contra fun h => hab (axis_unique h ha hb)

theorem centre_incidence {t : ℝ} (ht : t ≠ 0) (a : Roots m) :
    axis a 0 ∧ ¬side a 0 t := by simp [axis,tangent,Ne.symm ht]

local instance : Fintype (Roots m) := Fintype.ofFinite _

theorem polygon_counts (m : ℕ) [NeZero m] :
    let S := (univ : Finset (Roots m))
    S.card = m ∧ (S.sym2.filter Sym2.IsDiag).card = m ∧
      (S.sym2.filter fun p => ¬p.IsDiag).card = m*(m-1)/2 := by
  intro S
  have hc : S.card = m := by
    rw [show S = univ from rfl,card_univ,← Nat.card_eq_fintype_card]
    exact Complex.card_rootsOfUnity m
  have hd : S.sym2.filter Sym2.IsDiag = S.image Sym2.diag := by
    ext p
    induction p using Sym2.ind with
    | _ a b =>
      rw [mem_filter,Sym2.mk_isDiag_iff]
      constructor
      · rintro ⟨_,rfl⟩
        exact mem_image.mpr ⟨a,mem_univ _,rfl⟩
      · intro h
        obtain ⟨c,_,he⟩ := mem_image.mp h
        exact ⟨by simp [S],Sym2.mk_isDiag_iff.mp (he ▸ Sym2.diag_isDiag c)⟩
  have hn : (S.sym2.filter Sym2.IsDiag).card = m := by
    rw [hd,card_image_of_injective _ Sym2.diag_injective,hc]
  refine ⟨hc,hn,?_⟩
  have h := card_filter_add_card_filter_not (s := S.sym2) Sym2.IsDiag
  rw [hn,card_sym2,hc,Nat.choose_two_right] at h
  rw [Nat.add_sub_cancel, Nat.add_mul, one_mul] at h
  have : m*(m-1) + 2*m = m*m + m := by rw [Nat.mul_sub]; have := Nat.le_mul_self m; omega
  omega

theorem polygon_incidences (m : ℝ) (hm : 3 ≤ m) :
    let I := m + 3*m*(m-1)/2 + 2*m
    I = 3*m*(m+1)/2 ∧ I / (2*m)^2 = 3*(m+1)/(8*m) := by
  dsimp
  have : 0 < m := by linarith
  constructor
  · ring
  · field_simp; ring

theorem polygon_limit : Tendsto (fun m : ℕ => 3*((m:ℝ)+1)/(8*m)) atTop (𝓝 (3/8 : ℝ)) := by
  have ht := tendsto_const_nhds (x := (3/8 : ℝ)) |>.add
    (tendsto_const_nhds (x := (3/8 : ℝ)) |>.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)))
  rw [add_zero] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with m hm
  field_simp

end
end IncidenceBoundAbovePseudolineArrangements.Polygon
