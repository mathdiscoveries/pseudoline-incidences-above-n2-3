/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import IncidenceBoundAbovePseudolineArrangements.Bridge
public import IncidenceBoundAbovePseudolineArrangements.Finite
public import IncidenceBoundAbovePseudolineArrangements.Wiring.Descents
public import IncidenceBoundAbovePseudolineArrangements.Wiring.Surplus

/-! # Exceptional vertices
Take the cutoff from the grid estimate. Pair counting bounds the number
of discarded vertices independently of n. Bonferroni then gives the linear
bound needed for the additional edges in the grid calculation.
-/

public section
namespace IncidenceBoundAbovePseudolineArrangements
open Finset
open PseudolineNOver3LowerBou (WiringDiagram truncated_wiring)
open PseudolineNOver3LowerBou.WiringDiagram (charge)
open scoped Classical
variable {n : ℕ}

private theorem charge_bound {m M : ℕ} (hM : 2 ≤ M) :
    beta * ((m : ℝ) * (m - 1) - (if M < m then (m : ℝ)^2 else 0)) +
      126/1000 * (3 - m) - m ≤ if m ≤ M then charge m else 0 := by
  by_cases h : m ≤ M
  · simp [h,not_lt.mpr h,charge]
  · have ht : (3 : ℝ) ≤ m := by exact_mod_cast (show 3 ≤ m by omega)
    rw [ite_eq_left (not_le.mp h), ite_eq_right h]
    linarith [mul_nonneg beta_bounds.1.le (Nat.cast_nonneg (α := ℝ) m)]

private theorem combine (W : WiringDiagram n) {M : ℕ} (hM : 2 ≤ M)
    {δ : ℝ} (hn : 2 ≤ δ*n)
    (hw : (∑ s ∈ range W.len, if W.mult s ≤ M then charge (W.mult s) else 0) ≤ δ/2*n^2) :
    beta * ((n : ℝ)^2 - ∑ s ∈ range W.len, if M < W.mult s then (W.mult s : ℝ)^2 else 0)
      - δ*n^2 ≤ ∑ s ∈ range W.len, (W.mult s : ℝ) := by
  have h := (sum_le_sum (s := range W.len)
    (fun s _ => charge_bound (m := W.mult s) hM)).trans hw
  rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, ← mul_sum,
    sum_sub_distrib, W.sum_mult_mul_pred] at h
  have h1 := mul_le_mul_of_nonneg_right hn (Nat.cast_nonneg (α := ℝ) n)
  have h2 := mul_le_mul_of_nonneg_right beta_bounds.2.le (Nat.cast_nonneg (α := ℝ) n)
  linarith [W.sum_deficit]

private theorem count_big (A : PseudolineArrangement n) {a : ℝ} (ha : 0 < a) :
    ((A.vertices.filter fun v => ⌊a*n⌋₊ < A.mult v).card : ℝ) ≤ 2/a^2 := by
  let B := A.vertices.filter fun v => ⌊a*n⌋₊ < A.mult v
  have hn := A.n_pos
  have h : (B.card : ℝ) * (a*n)^2 ≤ 2 * (n : ℝ)^2 := by
    calc
      _ = ∑ _v ∈ B, (a*n)^2 := by simp
      _ ≤ ∑ v ∈ B, 2 * ((A.mult v * (A.mult v - 1) : ℕ) : ℝ) := by
        refine sum_le_sum fun v hv => ?_
        obtain ⟨h1,h2⟩ := mem_filter.mp hv
        have hr := A.mult_two v h1
        have hr' : (2 : ℝ) ≤ A.mult v := by exact_mod_cast hr
        have h3 : a*n < A.mult v := (Nat.floor_lt (by positivity)).mp h2
        rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ A.mult v), Nat.cast_one]
        nlinarith [sq_le_sq₀ (by positivity : 0 ≤ a*n) (by positivity : (0:ℝ) ≤ A.mult v) |>.mpr h3.le]
      _ ≤ ∑ v ∈ A.vertices, 2 * ((A.mult v * (A.mult v - 1) : ℕ) : ℝ) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intros; positivity)
      _ ≤ _ := by
        rw [← mul_sum, ← Nat.cast_sum, (incidence_counts A).2.2, sq]
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.mul_le_mul_left n (Nat.sub_le n 1))
          (by norm_num)
  rw [mul_pow, ← mul_assoc] at h
  exact (le_div_iff₀ (by positivity)).mpr (le_of_mul_le_mul_right h (by positivity))

theorem exceptional : ExceptionalEstimate := by
  intro δ hδ
  obtain ⟨a,ha,hw⟩ := truncated_wiring (show 0 < δ/2 by positivity)
  obtain ⟨q,hq⟩ := exists_nat_gt (2/a^2)
  obtain ⟨k,hk⟩ := exists_nat_gt (max (2/δ) (2/a))
  refine ⟨3 + k + q + q^2, fun n hn A => ?_⟩
  have hn3 : 3 ≤ n := by omega
  by_cases h : ∃ p, ∀ i, p ∈ A.line i
  · obtain ⟨p,hp⟩ := h
    have hv : p ∈ A.vertices := (A.mem_vertices p).mpr
      ⟨⟨0,by omega⟩,⟨1,by omega⟩,by simp,hp _,hp _⟩
    have hm : A.mult p = n := by simp [PseudolineArrangement.mult,hp]
    refine ⟨{p}, singleton_subset_iff.mpr hv, by rw [card_singleton]; omega, ?_⟩
    rw [sum_singleton,hm,sub_self,mul_zero]
    exact (sub_nonpos.mpr (by positivity)).trans (sum_nonneg fun _ _ => by positivity)
  obtain ⟨W,hW⟩ := A.wiring h
  let M := ⌊a*n⌋₊
  let B := A.vertices.filter fun v => M < A.mult v
  have hB : B.card ≤ q := by exact_mod_cast ((count_big A ha).trans hq.le)
  refine ⟨B,filter_subset _ _,by omega,?_⟩
  have hsq : (B.card : ℝ)^2 ≤ n := by
    exact_mod_cast (Nat.pow_le_pow_left hB 2).trans (show q^2 ≤ n by omega)
  have hn' : (k : ℝ) ≤ n := by exact_mod_cast (show k ≤ n by omega)
  obtain ⟨hd,ha'⟩ := max_le_iff.mp (hk.le.trans hn')
  rw [div_le_iff₀ hδ, mul_comm] at hd
  rw [div_le_iff₀ ha, mul_comm] at ha'
  have hbig : ∑ s ∈ range W.len, (if M < W.mult s then (W.mult s : ℝ) else 0) ≤ 2*n := by
    have hsum : (∑ v ∈ B, (A.mult v : ℝ)) ≤ 2*n := by linarith [A.sum_mult_le B]
    unfold B at hsum
    rw [sum_filter, hW (fun r => if M < r then (r : ℝ) else 0)] at hsum
    exact hsum
  unfold B
  rw [sum_filter, hW (fun r => if M < r then (r : ℝ)^2 else 0), hW (fun r => (r : ℝ))]
  exact combine W (M := M) (Nat.le_floor (by push_cast; exact ha')) hd (hw n W hn3 ha' hbig)

end IncidenceBoundAbovePseudolineArrangements
