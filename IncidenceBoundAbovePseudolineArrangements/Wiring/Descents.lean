/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import IncidenceBoundAbovePseudolineArrangements.Wiring.Order
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Tactic.Positivity

/-! # Counting descents
The finite grid estimate only needs Melchior's inequality up to a linear
error. Count adjacent inverted labels before and after a block reversal.
-/

public section
namespace PseudolineNOver3LowerBou.WiringDiagram
open Finset
variable {n : ℕ} (W : WiringDiagram n)

private noncomputable def down (s c : ℕ) : ℝ :=
  if hc : c+1 < n then
    if (W.pos s).symm ⟨c+1,hc⟩ < (W.pos s).symm ⟨c, Nat.lt_of_succ_lt hc⟩ then 1 else 0
  else 0

private theorem same_label {s c : ℕ} (hs : s < W.len) (hc : c < n)
    (hout : c < W.lo s ∨ (W.hi s : ℕ) < c) :
    (W.pos (s+1)).symm ⟨c,hc⟩ = (W.pos s).symm ⟨c,hc⟩ := by
  apply (W.pos (s+1)).injective
  rw [Equiv.apply_symm_apply, W.stay s hs, Equiv.apply_symm_apply]
  rw [Equiv.apply_symm_apply]
  exact hout

private theorem step_down {s : ℕ} (hs : s < W.len) (c : ℕ) :
    (if c ∈ Ico (W.lo s : ℕ) (W.hi s) then 1 else 0 : ℝ) ≤
    W.down (s+1) c - W.down s c + (if c = (W.lo s : ℕ)-1 then 1 else 0) +
      (if c = (W.hi s : ℕ) then 1 else 0) := by
  have hl := W.lo_lt_hi s hs
  simp only [mem_Ico, down]
  by_cases h : (W.lo s : ℕ) ≤ c ∧ c < W.hi s
  · have hc : c+1 < n := by omega
    have hp : (W.pos s).symm ⟨c, Nat.lt_of_succ_lt hc⟩ < (W.pos s).symm ⟨c+1,hc⟩ := by
      apply W.increasing s hs <;> rw [Equiv.apply_symm_apply]
      · exact h.1
      · rw [Equiv.apply_symm_apply]; exact Nat.lt_succ_self _
      · exact h.2
    have hn : (W.pos (s+1)).symm ⟨c+1,hc⟩ < (W.pos (s+1)).symm ⟨c,Nat.lt_of_succ_lt hc⟩ := by
      have a := W.step hs ((W.pos (s+1)).symm ⟨c+1,hc⟩)
      have b := W.step hs ((W.pos (s+1)).symm ⟨c,Nat.lt_of_succ_lt hc⟩)
      simp only [Equiv.apply_symm_apply] at a b
      apply W.increasing s hs <;> omega
    simp only [ite_eq_left h, dif_pos hc, ite_eq_right (not_lt.mpr hp.le), ite_eq_left hn]
    split_ifs <;> norm_num
  · rw [ite_eq_right h]
    by_cases hb : c = (W.lo s : ℕ)-1 ∨ c = (W.hi s : ℕ)
    · rcases hb with h1|h1 <;> rw [ite_eq_left h1] <;> split_ifs <;> norm_num
    · by_cases hc : c+1 < n
      · simp only [dif_pos hc, W.same_label hs hc (by omega),
          W.same_label hs (Nat.lt_of_succ_lt hc) (by omega), sub_self]
        split_ifs <;> norm_num
      · simp only [dif_neg hc, sub_self]
        split_ifs <;> norm_num

theorem sum_deficit : -(n : ℝ) ≤ ∑ s ∈ range W.len, (3 - (W.mult s : ℝ)) := by
  let D (s : ℕ) := ∑ c ∈ range n, W.down s c
  have step (s : ℕ) (hs : s ∈ range W.len) :
      D s - D (s+1) ≤ 3 - (W.mult s : ℝ) := by
    have a := sum_le_sum (s := range n) (fun c _ => W.step_down (mem_range.mp hs) c)
    have hh := W.lo_lt_hi s (mem_range.mp hs)
    have hl : (W.lo s : ℕ)-1 < n := by omega
    have hi := (W.hi s).isLt
    have hs' : Ico (W.lo s : ℕ) (W.hi s) ⊆ range n := fun c hc =>
      mem_range.mpr ((mem_Ico.mp hc).2.trans hi)
    rw [sum_ite_mem, inter_eq_right.mpr hs', sum_const, Nat.card_Ico, nsmul_eq_mul,
      Nat.cast_sub (show (W.lo s : ℕ) ≤ W.hi s from hh.le), sum_add_distrib,
      sum_add_distrib, sum_sub_distrib, sum_ite_eq', sum_ite_eq',
      ite_eq_left (mem_range.mpr hl), ite_eq_left (mem_range.mpr hi)] at a
    have b : (W.hi s : ℝ) + 1 = (W.lo s : ℝ) + W.mult s := by
      exact_mod_cast W.hi_eq (mem_range.mp hs)
    unfold D
    linarith
  have ht := sum_le_sum step
  rw [sum_range_sub'] at ht
  have h0 : 0 ≤ D 0 := sum_nonneg fun c _ => by unfold down; split_ifs <;> norm_num
  have he : D W.len ≤ ∑ _c ∈ range n, (1 : ℝ) :=
    sum_le_sum fun c _ => by unfold down; split_ifs <;> norm_num
  simp at he
  linarith

end PseudolineNOver3LowerBou.WiringDiagram
