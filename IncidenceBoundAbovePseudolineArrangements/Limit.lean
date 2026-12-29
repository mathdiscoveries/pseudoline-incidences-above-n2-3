/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import IncidenceBoundAbovePseudolineArrangements.Estimate

/-! # The limit statement
The uniform exceptional set estimate also yields Theorem A. A finite set of
at most q vertices contributes no more than the q highest ranks.
-/

public section
namespace IncidenceBoundAbovePseudolineArrangements
open Finset Filter Topology
open scoped Classical

private theorem top_sum {q : ℕ} (s : Finset ℕ) (hs : s.card ≤ q)
    (f : ℕ → ℝ) (hf : Antitone f) (hp : 0 ≤ f q) :
    ∑ j ∈ s, f j ≤ ∑ j ∈ range q, f j := by
  let g := fun j => max (f j - f q) 0
  calc
    _ ≤ ∑ j ∈ s, (g j + f q) := sum_le_sum fun j _ => by
      have h : f j - f q ≤ g j := le_max_left _ _
      linarith
    _ ≤ ∑ j ∈ range q, (g j + f q) := by
      rw [sum_add_distrib, sum_add_distrib, sum_const, sum_const, card_range,
        nsmul_eq_mul, nsmul_eq_mul]
      refine add_le_add ?_ (mul_le_mul_of_nonneg_right (by exact_mod_cast hs) hp)
      rw [← sum_filter_of_ne (s := s) (p := fun i => i < q) (f := g) (by
        intro i _ hi
        exact lt_of_not_ge (fun h => hi (max_eq_right (sub_nonpos.mpr (hf h)))))]
      exact sum_le_sum_of_subset_of_nonneg (fun i hi => mem_range.mpr (mem_filter.mp hi).2)
        fun _ _ _ => le_max_right _ _
    _ = _ := sum_congr rfl fun i hi => by
      unfold g
      rw [max_eq_left (sub_nonneg.mpr (hf (mem_range.mp hi).le)), sub_add_cancel]

private theorem majorize {n q : ℕ} (A : PseudolineArrangement n)
    (s : Finset Plane) (hs : s ⊆ A.vertices) (hq : s.card ≤ q) :
    (∑ v ∈ s, (A.mult v : ℝ)^2) / (n : ℝ)^2 ≤ ∑ j ∈ range q, A.fraction j ^ 2 := by
  let r (v : ↥s) := A.ranking.symm ⟨v.val, hs v.property⟩
  let j (v : ↥s) := (r v).val
  have hinj : Function.Injective j := fun x y h =>
    Subtype.ext (congrArg (fun v : ↥A.vertices => v.val) (A.ranking.symm.injective (Fin.ext h)))
  have hc : (s.attach.image j).card ≤ q := card_image_le.trans (by rwa [card_attach])
  refine le_trans (le_of_eq ?_) (top_sum _ hc (fun i => A.fraction i ^ 2)
    (fun i l h => pow_le_pow_left₀ (A.fraction_mem l).1 (A.fraction_antitone h) 2)
    (sq_nonneg _))
  rw [sum_image hinj.injOn, ← sum_attach s (fun v => (A.mult v : ℝ)^2), sum_div]
  refine sum_congr rfl fun v _ => ?_
  have he : A.ranking (r v) = ⟨v.val,hs v.property⟩ := A.ranking.apply_symm_apply _
  rw [PseudolineArrangement.fraction, dite_eq_left (show j v < A.vertices.card from (r v).isLt),
    div_pow]
  change _ = (A.mult (A.ranking (r v)) : ℝ)^2 / (n : ℝ)^2
  rw [he]

/-- Theorem A with the ranks indexed from zero. The proof also allows pencils. -/
theorem limit_bound {n : ℕ → ℕ} (A : ∀ i, PseudolineArrangement (n i))
    {m : ℕ → ℝ} {L : ℝ} (hn : Tendsto n atTop atTop)
    (hm : ∀ j, Tendsto (fun i => (A i).fraction j) atTop (𝓝 (m j)))
    (hL : Tendsto (fun i => (A i).density) atTop (𝓝 L)) :
    beta * (1 - ∑' j, m j ^ 2) ≤ L := by
  have hs := (profile_mass (A := A) hn hm).2.2.1
  by_contra! h
  let δ := (beta * (1 - ∑' j, m j ^ 2) - L) / 2
  obtain ⟨q,hq⟩ := exceptional δ (by unfold δ; linarith)
  have hx : beta * (1 - ∑ j ∈ range q, m j ^ 2) - δ ≤ L := by
    have hp := tendsto_finsetSum (range q) fun j _ => (hm j).pow 2
    refine le_of_tendsto_of_tendsto
      ((tendsto_const_nhds.mul (tendsto_const_nhds.sub hp)).sub tendsto_const_nhds) hL ?_
    filter_upwards [hn.eventually (eventually_ge_atTop q)] with i hi
    obtain ⟨s,hs,hc,he⟩ := hq _ hi (A i)
    have h1 := mul_le_mul_of_nonneg_left (majorize (A i) s hs hc) beta_bounds.1.le
    have h2 : beta * (1 - (∑ v ∈ s, ((A i).mult v : ℝ)^2) / (n i : ℝ)^2) - δ ≤ (A i).density := by
      have hn' := (A i).n_pos
      unfold PseudolineArrangement.density
      field_simp
      linarith
    linarith
  have hb := hs.sum_le_tsum (range q) (fun i _ => sq_nonneg _)
  unfold δ at hx
  linarith [mul_le_mul_of_nonneg_left hb beta_bounds.1.le]

/-- The two rank bounds following the Bonferroni estimate in §0. -/
theorem profile_bounds {n : ℕ → ℕ} (A : ∀ i, PseudolineArrangement (n i))
    {m : ℕ → ℝ} (hn : Tendsto n atTop atTop)
    (hm : ∀ j, Tendsto (fun i => (A i).fraction j) atTop (𝓝 (m j))) :
    (∀ j, m j ≤ 1 / ((j : ℝ) + 1)) ∧ (∑' j, m j ^ 2) ≤ m 0 ∧ m 0 ≤ 1 := by
  have ha : Antitone m := fun i j hij => le_of_tendsto_of_tendsto (hm j) (hm i)
    (.of_forall fun t => (A t).fraction_antitone hij)
  have hb (j : ℕ) : m j ∈ Set.Icc (0 : ℝ) 1 :=
    isClosed_Icc.mem_of_tendsto (hm j) (.of_forall fun i => (A i).fraction_mem j)
  obtain ⟨hs,h1,hsq,-⟩ := profile_mass (A := A) hn hm
  refine ⟨fun j => ?_,?_,(hb 0).2⟩
  · have h := (sum_le_sum (s := range (j+1))
      (fun i hi => ha (Nat.le_of_lt_succ (mem_range.mp hi)))).trans
        ((hs.sum_le_tsum _ (fun i _ => (hb i).1)).trans h1)
    rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,mul_comm] at h
    exact (le_div_iff₀ (by positivity)).mpr h
  · calc
      _ ≤ ∑' j, m 0 * m j := hsq.tsum_le_tsum
        (fun j => by rw [sq]; exact mul_le_mul_of_nonneg_right (ha (Nat.zero_le _)) (hb j).1)
        (hs.mul_left _)
      _ ≤ _ := by rw [tsum_mul_left]; exact mul_le_of_le_one_right (hb 0).1 h1

end IncidenceBoundAbovePseudolineArrangements
