/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import IncidenceBoundAbovePseudolineArrangements.Profile
public import Mathlib.Tactic.LinearCombination

/-!
# From a limiting inequality to uniform finite estimates

A bounded number of exceptional vertices suffices if the normalized incidence
bound holds for all limit profiles. This formulation lets us handle both
finite assertions by the same argument, without taking limits of discontinuous
cutoffs.
-/

public section
namespace IncidenceBoundAbovePseudolineArrangements
open Finset Filter Topology
open scoped Classical

/-- A uniform estimate allowing a bounded set of exceptional vertices. -/
@[expose] def ExceptionalEstimate : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ q : ℕ, ∀ n ≥ q, ∀ A : PseudolineArrangement n,
    ∃ s ⊆ A.vertices, s.card ≤ q ∧
      beta * ((n : ℝ)^2 - ∑ v ∈ s, (A.mult v : ℝ)^2) - δ * (n : ℝ)^2 ≤
        ∑ v ∈ A.vertices, (A.mult v : ℝ)

/-- Failure produces a sequence contradicting Theorem A. No member is a pencil. -/
theorem counterprofile (h : ¬ ExceptionalEstimate) :
    ∃ (n : ℕ → ℕ) (A : ∀ i, PseudolineArrangement (n i)) (L : ℝ) (m : ℕ → ℝ),
      Tendsto n atTop atTop ∧ (∀ i, 2 ≤ n i) ∧
      (∀ i, ∀ v ∈ (A i).vertices, (A i).mult v < n i) ∧
      Tendsto (fun i => (A i).density) atTop (𝓝 L) ∧
      (∀ j, Tendsto (fun i => (A i).fraction j) atTop (𝓝 (m j))) ∧
      L < beta * (1 - ∑' j, m j ^ 2) := by
  unfold ExceptionalEstimate at h
  push Not at h
  obtain ⟨δ, hδ, h⟩ := h
  choose n hn A hA using fun i : ℕ => h (i+2)
  obtain ⟨φ,L,m,hφ,hL,hm⟩ := extract_profile A
  have ht : Tendsto (n ∘ φ) atTop atTop :=
    (tendsto_atTop_mono (f := id) (g := n) (fun i => le_trans (Nat.le_add_right i 2) (hn i))
      tendsto_id).comp hφ.tendsto_atTop
  refine ⟨n ∘ φ, fun i => A (φ i), L, m, ht, fun i => (Nat.le_add_left 2 _).trans (hn _),
    ?_, hL, hm, ?_⟩
  · intro i v hv
    refine lt_of_le_of_ne ((A (φ i)).mult_le v) fun he => ?_
    have bad := hA (φ i) {v} (singleton_subset_iff.mpr hv) (by simp)
    change (A (φ i)).mult v = n (φ i) at he
    rw [sum_singleton, he, sub_self, mul_zero] at bad
    exact (not_lt_of_ge ((sub_nonpos.mpr (mul_nonneg hδ.le (sq_nonneg _))).trans
      (sum_nonneg fun _ _ => Nat.cast_nonneg _))) bad
  · have hs := (profile_mass (A := fun i => A (φ i)) ht hm).2.2.1
    have bound (s : Finset ℕ) : L ≤ beta * (1 - ∑ j ∈ s, m j ^ 2) - δ := by
      have hp := tendsto_finsetSum s fun j _ => (hm j).pow 2
      refine le_of_tendsto_of_tendsto hL
        ((tendsto_const_nhds.mul (tendsto_const_nhds.sub hp)).sub tendsto_const_nhds) ?_
      filter_upwards [hφ.tendsto_atTop.eventually (eventually_ge_atTop s.card)] with i hi
      obtain ⟨t, ht', hts, he⟩ := (A (φ i)).select s
      have bad := hA (φ i) t ht' (hts.trans (hi.trans (Nat.le_add_right _ 2)))
      have hn' := (A (φ i)).n_pos
      rw [he 2 (by decide), PseudolineArrangement.density]
      field_simp
      linarith
    have hb : L ≤ beta * (1 - ∑' j, m j ^ 2) - δ :=
      ge_of_tendsto ((tendsto_const_nhds.mul (tendsto_const_nhds.sub hs.hasSum)).sub
        tendsto_const_nhds) (.of_forall bound)
    linarith

variable {n : ℕ} (A : PseudolineArrangement n)

/-- Discard the selected vertices below the inclusive cutoff. -/
theorem cutoff_loss (ε : ℝ) (h : 0 ≤ ε) (s : Finset Plane) (hs : s ⊆ A.vertices) :
    (∑ v ∈ s, (A.mult v : ℝ)^2) ≤
      (∑ v ∈ A.vertices.filter (fun v => ε * n ≤ (A.mult v : ℝ)), (A.mult v : ℝ)^2) +
        ε * n * ∑ v ∈ s, (A.mult v : ℝ) := by
  let p := fun v => ε * n ≤ (A.mult v : ℝ)
  rw [← sum_filter_add_sum_filter_not s p]
  refine add_le_add (sum_le_sum_of_subset_of_nonneg (filter_subset_filter p hs)
    (fun _ _ _ => sq_nonneg _)) ?_
  rw [mul_sum]
  refine (sum_le_sum ?_).trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    (fun _ _ _ => by positivity))
  intro v hv
  rw [sq]
  exact mul_le_mul_of_nonneg_right (le_of_not_ge (mem_filter.mp hv).2) (Nat.cast_nonneg _)

/-- Average degree and rounding, retaining the strict surplus before rounding. -/
theorem high_degree (hn : 200000 ≤ n)
    (hI : (1/3 + 1/100000 : ℝ) * (n : ℝ)^2 < ∑ v ∈ A.vertices, (A.mult v : ℝ)) :
    ∃ i, ⌈(n : ℝ) / 3⌉₊ + 1 ≤ (A.verticesOn i).card := by
  obtain ⟨i, hi⟩ := (incidence_counts A).2.1
  refine ⟨i, ?_⟩
  have h := (lt_div_iff₀ A.n_pos).mpr
    (show ((n : ℝ)/3 + n/100000)*n < ∑ v ∈ A.vertices, (A.mult v : ℝ) by linarith)
  have hc := Nat.ceil_lt_add_one (by positivity : 0 ≤ (n : ℝ) / 3)
  have hn' : (200000 : ℝ) ≤ n := by exact_mod_cast hn
  have : (⌈(n : ℝ) / 3⌉₊ : ℝ) + 1 ≤ (A.verticesOn i).card := by linarith
  exact_mod_cast this

/-- Exact margin after taking a limit under the cap. -/
theorem beta_margin : 1/3 + 17/1000000 < beta * (199/200) := by norm_num [beta]

private theorem selected_bound (q : ℕ) (hn : 1000 * q^2 ≤ n)
    (s : Finset Plane) (hs : s.card ≤ q) :
    (∑ v ∈ s, (A.mult v : ℝ)) ≤ (1001/1000 : ℝ) * n := by
  have h : (1000 : ℝ) * (s.card : ℝ)^2 ≤ n := by
    exact_mod_cast (show 1000 * s.card^2 ≤ n by exact le_trans (by gcongr) hn)
  linarith [A.sum_mult_le s, sq_nonneg (s.card : ℝ)]

/-- Section 7, using a uniform bound on the number of selected vertices. -/
theorem finite_conclusions (he : ExceptionalEstimate) :
    (∀ ε : ℝ, 0 < ε → ε < 1 → ∃ N : ℕ, ∀ n ≥ N, ∀ A : PseudolineArrangement n,
      (89828723 / 268125000 : ℝ) *
        ((n : ℝ)^2 - ∑ v ∈ A.vertices.filter (fun v => ε * n ≤ (A.mult v : ℝ)),
          (A.mult v : ℝ)^2) - ε * (n : ℝ)^2 ≤ ∑ v ∈ A.vertices, (A.mult v : ℝ)) ∧
    (∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ A : PseudolineArrangement n,
      ((∀ v ∈ A.vertices, (A.mult v : ℝ) ≤ (n : ℝ) / 200) →
        (1/3 + 1/100000 : ℝ) * (n : ℝ)^2 < (∑ v ∈ A.vertices, (A.mult v : ℝ)) ∧
        ∃ i, ⌈(n : ℝ) / 3⌉₊ + 1 ≤ (A.verticesOn i).card) ∧
      ((∀ i, (A.verticesOn i).card ≤ ⌈(n : ℝ) / 3⌉₊) →
        ∃ v ∈ A.vertices, (n : ℝ) / 200 < (A.mult v : ℝ))) := by
  constructor
  · intro ε hε _
    obtain ⟨q, hq⟩ := he (ε/4) (by positivity)
    refine ⟨max q (1000*q^2), fun n hn B => ?_⟩
    obtain ⟨s, hs, hc, hb⟩ := hq n (le_max_left _ _ |>.trans hn) B
    have ht := selected_bound B q ((le_max_right _ _).trans hn) s hc
    have hl := cutoff_loss B ε hε.le s hs
    unfold beta at hb
    linarith only [hb, hl, mul_le_mul_of_nonneg_left ht (show 0 ≤ ε*n by positivity),
      show 0 ≤ ε*(n : ℝ)^2 by positivity]
  · obtain ⟨q,hq⟩ := he (1/1000000) (by norm_num)
    refine ⟨max 200000 (max q (1000*q^2)), fun n hn B => ?_⟩
    obtain ⟨hn', hq', hs'⟩ := (show 200000 ≤ n ∧ q ≤ n ∧ 1000*q^2 ≤ n by omega)
    suffices hh : (∀ v ∈ B.vertices, (B.mult v : ℝ) ≤ (n : ℝ)/200) →
        (1/3 + 1/100000 : ℝ) * (n : ℝ)^2 < (∑ v ∈ B.vertices, (B.mult v : ℝ)) ∧
        ∃ i, ⌈(n : ℝ) / 3⌉₊ + 1 ≤ (B.verticesOn i).card by
      refine ⟨hh, fun hd => ?_⟩
      by_contra! h
      obtain ⟨i,hi⟩ := (hh h).2
      exact Nat.not_succ_le_self _ (hi.trans (hd i))
    intro hcap
    obtain ⟨s, hs, hc, hb⟩ := hq n hq' B
    have ht := selected_bound B q hs' s hc
    have hl : (∑ v ∈ s, (B.mult v : ℝ)^2) ≤ (n : ℝ) / 200 * ∑ v ∈ s, (B.mult v : ℝ) := by
      rw [mul_sum]
      refine sum_le_sum fun v hv => ?_
      rw [sq]
      exact mul_le_mul_of_nonneg_right (hcap v (hs hv)) (Nat.cast_nonneg _)
    refine (fun hI => ⟨hI, high_degree B hn' hI⟩) ?_
    unfold beta at hb
    linarith only [hb, hl, mul_le_mul_of_nonneg_left ht (show 0 ≤ (n : ℝ)/200 by positivity),
      sq_pos_of_pos B.n_pos]

end IncidenceBoundAbovePseudolineArrangements
