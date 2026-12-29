/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import IncidenceBoundAbovePseudolineArrangements.Counting
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Order.Filter.AtTopBot.Archimedean
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Sequences
public import Mathlib.Tactic.FieldSimp

/-!
# Multiplicity profiles

We sort the vertices by decreasing multiplicity and pad the sequence with
zeros. In a coordinatewise limit along sizes tending to infinity, even the
sum of the unsquared limiting fractions is at most one.
-/

@[expose] public section
noncomputable section
namespace IncidenceBoundAbovePseudolineArrangements
open scoped Classical
open Finset Filter Topology

/-- Coefficient of the corrected quadratic term. -/
def beta : ℝ := 89828723 / 268125000

theorem beta_bounds : 0 < beta ∧ beta < 1/2 := by norm_num [beta]

namespace PseudolineArrangement
variable {n : ℕ} (A : PseudolineArrangement n)

include A in
theorem n_pos : 0 < (n : ℝ) := by have := A.positive; positivity
theorem mult_le (v : Plane) : A.mult v ≤ n := by
  simpa [mult] using (card_filter_le (univ : Finset (Fin n)) (fun i => v ∈ A.line i))

theorem mult_two (v : Plane) (hv : v ∈ A.vertices) : 2 ≤ A.mult v := by
  obtain ⟨i,j,h,hi,hj⟩ := (A.mem_vertices v).mp hv
  exact one_lt_card.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩, j,
    mem_filter.mpr ⟨mem_univ _, hj⟩, h⟩

/-- The fraction of n² accounted for by incidences. -/
def density : ℝ := (∑ v ∈ A.vertices, (A.mult v : ℝ)) / (n : ℝ)^2

theorem density_mem : A.density ∈ Set.Icc (0 : ℝ) 1 := by
  unfold density
  have hn := A.n_pos
  refine ⟨div_nonneg (sum_nonneg fun _ _ => Nat.cast_nonneg _) (sq_nonneg _), (div_le_iff₀ (by positivity : 0 < (n : ℝ)^2)).mpr ?_⟩
  rw [one_mul]
  norm_cast
  calc
    _ ≤ ∑ v ∈ A.vertices, A.mult v * (A.mult v - 1) :=
      sum_le_sum fun v hv => Nat.le_mul_of_pos_right _ (by have := A.mult_two v hv; omega)
    _ ≤ _ := by rw [(incidence_counts A).2.2, sq]; exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)

/-- Enumeration by decreasing multiplicity, breaking ties by the initial enumeration. -/
def ranking : Fin A.vertices.card ≃ ↥A.vertices :=
  let e := A.vertices.equivFin.symm
  (Tuple.sort fun i => OrderDual.toDual (A.mult (e i))).trans e

/-- Zero-based, normalized multiplicities, extended by zero past the last rank. -/
def fraction (j : ℕ) : ℝ :=
  if h : j < A.vertices.card then (A.mult (A.ranking ⟨j,h⟩) : ℝ) / n else 0

theorem fraction_mem (j : ℕ) : A.fraction j ∈ Set.Icc (0 : ℝ) 1 := by
  unfold fraction
  split
  · refine ⟨by positivity, (div_le_iff₀ A.n_pos).mpr ?_⟩
    rw [one_mul]
    exact_mod_cast A.mult_le _
  · exact ⟨le_rfl, zero_le_one⟩

theorem fraction_antitone : Antitone A.fraction := by
  intro i j hij
  by_cases h : j < A.vertices.card
  · have hi := hij.trans_lt h
    rw [fraction, dite_eq_left h, fraction, dite_eq_left hi]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply Nat.cast_le.mpr
    exact Tuple.monotone_sort (fun i => OrderDual.toDual (A.mult (A.vertices.equivFin.symm i)))
      (show (⟨i, hi⟩ : Fin A.vertices.card) ≤ ⟨j,h⟩ from hij)
  · rw [fraction, dite_eq_right h]
    exact (A.fraction_mem i).1

/-- Convert any finite set of ranks into a set of actual vertices for both moments. -/
theorem select (s : Finset ℕ) :
    ∃ t ⊆ A.vertices, t.card ≤ s.card ∧
      ∀ d : ℕ, 0 < d → (∑ j ∈ s, (A.fraction j)^d) =
        (∑ v ∈ t, (A.mult v : ℝ)^d) / (n : ℝ)^d := by
  let u := s.filter (· < A.vertices.card)
  let f : ↥u → Plane := fun j => A.ranking ⟨j.val, (mem_filter.mp j.property).2⟩
  have hf : Function.Injective f := by
    intro i j he
    exact Subtype.ext (congrArg Fin.val (A.ranking.injective (Subtype.ext he)))
  refine ⟨u.attach.image f, ?_, ?_, ?_⟩
  · intro v hv
    obtain ⟨j, _, rfl⟩ := mem_image.mp hv
    exact (A.ranking _).property
  · exact card_image_le.trans (by rw [card_attach]; exact filter_subset _ _ |> card_le_card)
  · intro d hd
    have hu : (∑ j ∈ u, (A.fraction j)^d) = ∑ j ∈ s, (A.fraction j)^d := by
      apply sum_filter_of_ne
      intro j _ hj
      by_contra hn
      exact hj (by rw [fraction, dite_eq_right hn, zero_pow hd.ne'])
    rw [← hu, ← sum_attach u (fun j => (A.fraction j)^d), sum_image hf.injOn,
      div_eq_mul_inv, sum_mul]
    refine sum_congr rfl fun j _ => ?_
    rw [fraction, dite_eq_left (mem_filter.mp j.property).2, div_pow, div_eq_mul_inv]

theorem sum_mult_le (s : Finset Plane) :
    (∑ v ∈ s, (A.mult v : ℝ)) ≤ n + (s.card : ℝ)^2 / 2 := by
  have h := (few_large A s).trans (Nat.add_le_add_left
    (Nat.mul_le_mul_left _ (Nat.sub_le s.card 1)) _)
  have h' : 2 * (∑ v ∈ s, (A.mult v : ℝ)) ≤ 2 * n + (s.card : ℝ) * s.card := by
    exact_mod_cast h
  linarith

theorem sum_fraction_le (s : Finset ℕ) :
    (∑ j ∈ s, A.fraction j) ≤ 1 + ((s.card : ℝ)^2 / 2) / n := by
  obtain ⟨t, _, ht, h⟩ := A.select s
  have he := h 1 one_pos
  simp only [pow_one] at he
  rw [he, div_le_iff₀ A.n_pos, add_mul, one_mul, div_mul_cancel₀ _ A.n_pos.ne']
  refine (A.sum_mult_le t).trans ?_
  gcongr

end PseudolineArrangement

variable {n : ℕ → ℕ} {A : ∀ i, PseudolineArrangement (n i)} {m : ℕ → ℝ}

/-- Extract all the multiplicities and the incidence density in one subsequence. -/
theorem extract_profile (B : ∀ i, PseudolineArrangement (n i)) :
    ∃ (φ : ℕ → ℕ) (L : ℝ) (m : ℕ → ℝ), StrictMono φ ∧
      Tendsto (fun i => (B (φ i)).density) atTop (𝓝 L) ∧
      ∀ j, Tendsto (fun i => (B (φ i)).fraction j) atTop (𝓝 (m j)) := by
  have hc : IsCompact (Set.univ.pi (fun _ : ℕ => Set.Icc (0 : ℝ) 1)) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  obtain ⟨p, _, φ, hφ, hp⟩ := (isCompact_Icc.prod hc).tendsto_subseq
    (x := fun i => ((B i).density, (B i).fraction))
    (fun i => ⟨(B i).density_mem, fun j _ => (B i).fraction_mem j⟩)
  exact ⟨φ, p.1, p.2, hφ, (continuous_fst.tendsto p).comp hp,
    tendsto_pi_nhds.mp ((continuous_snd.tendsto p).comp hp)⟩

theorem profile_mass (hn : Tendsto n atTop atTop)
    (hm : ∀ j, Tendsto (fun i => (A i).fraction j) atTop (𝓝 (m j))) :
    Summable m ∧ (∑' j, m j) ≤ 1 ∧ Summable (fun j => m j ^ 2) ∧
      (∑' j, m j ^ 2) ≤ ∑' j, m j := by
  have hb (j : ℕ) : m j ∈ Set.Icc (0 : ℝ) 1 :=
    isClosed_Icc.mem_of_tendsto (hm j) (.of_forall fun i => (A i).fraction_mem j)
  have hs (s : Finset ℕ) : (∑ j ∈ s, m j) ≤ 1 := by
    have ht : Tendsto (fun i => (n i : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp hn
    have he : Tendsto (fun i => (1 : ℝ) + ((s.card : ℝ)^2 / 2) / n i) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop ht)
    rw [add_zero] at he
    exact le_of_tendsto_of_tendsto (tendsto_finsetSum s fun j _ => hm j) he
      (.of_forall fun i => (A i).sum_fraction_le s)
  have h := summable_of_sum_le (f := m) (fun j => (hb j).1) hs
  have hsq (j : ℕ) : m j ^ 2 ≤ m j := by nlinarith [(hb j).1, (hb j).2]
  have h₂ := Summable.of_nonneg_of_le (fun j => sq_nonneg _) hsq h
  exact ⟨h, le_of_tendsto h.hasSum (.of_forall hs), h₂, h₂.tsum_le_tsum hsq h⟩

end IncidenceBoundAbovePseudolineArrangements
