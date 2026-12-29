/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import IncidenceBoundAbovePseudolineArrangements.Definitions
public import Mathlib.Combinatorics.Enumerative.DoubleCounting
public import Mathlib.Tactic.Linarith

/-!
# Counting ordered pairs and incidences

Pairs of distinct lines have a unique intersection. In the dual count, pairs
of distinct vertices are on at most one common line. The latter gives a bound
on the total multiplicity of any selected set of vertices.
-/

public section
namespace IncidenceBoundAbovePseudolineArrangements
open scoped Classical
open Finset

variable {n : ℕ}

private theorem intersections (A : PseudolineArrangement n) (i j : Fin n) (h : i ≠ j)
    {x y : Plane} (hx : x ∈ A.line i ∩ A.line j) (hy : y ∈ A.line i ∩ A.line j) :
    x = y := by
  obtain ⟨p, hp, _⟩ := A.meet i j h
  rw [hp, Set.mem_singleton_iff] at hx hy
  exact hx.trans hy.symm

private theorem pairs (A : PseudolineArrangement n) :
    (∑ v ∈ A.vertices, A.mult v * (A.mult v - 1)) = n * (n - 1) := by
  let f := fun v => (univ.filter fun i => v ∈ A.line i).offDiag
  have hd : (A.vertices : Set Plane).PairwiseDisjoint f := by
    intro v _ w _ h
    refine disjoint_left.mpr fun p hp hq => h ?_
    obtain ⟨hi, hj, hn⟩ := mem_offDiag.mp hp
    obtain ⟨ki, kj, _⟩ := mem_offDiag.mp hq
    exact intersections A _ _ hn ⟨(mem_filter.mp hi).2, (mem_filter.mp hj).2⟩
      ⟨(mem_filter.mp ki).2, (mem_filter.mp kj).2⟩
  have hu : A.vertices.biUnion f = (univ : Finset (Fin n)).offDiag := by
    ext ⟨i,j⟩
    simp only [mem_biUnion, f, mem_offDiag, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨_, _, _, _, h⟩
      exact h
    · intro h
      obtain ⟨p, hp, _⟩ := A.meet i j h
      have hm : p ∈ A.line i ∩ A.line j := hp.symm ▸ Set.mem_singleton _
      exact ⟨p, (A.mem_vertices p).mpr ⟨i,j,h,hm⟩, hm.1, hm.2, h⟩
  have he := card_biUnion hd
  rw [hu] at he
  simpa [f, PseudolineArrangement.mult, Nat.mul_sub_one] using he.symm

/-- Counting incidences by lines and by vertices, the averaging bound on one
line, and the count of ordered pairs of distinct lines. -/
theorem incidence_counts {n : ℕ} (A : PseudolineArrangement n) :
    (∑ v ∈ A.vertices, A.mult v) = (∑ i, (A.verticesOn i).card) ∧
    (∃ i, (∑ v ∈ A.vertices, (A.mult v : ℝ)) / n ≤ ((A.verticesOn i).card : ℝ)) ∧
    (∑ v ∈ A.vertices, A.mult v * (A.mult v - 1)) = n * (n - 1) := by
  have hc : (∑ v ∈ A.vertices, A.mult v) = (∑ i, (A.verticesOn i).card) :=
    sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun v i => v ∈ A.line i)
  refine ⟨hc, ?_, pairs A⟩
  have hn := A.positive
  have hn' : (0 : ℝ) < n := by positivity
  obtain ⟨i, _, hi⟩ := exists_max_image (univ : Finset (Fin n))
    (fun i => (A.verticesOn i).card) ⟨⟨0, hn⟩, mem_univ _⟩
  refine ⟨i, (div_le_iff₀ hn').mpr ?_⟩
  norm_cast
  rw [hc, mul_comm]
  simpa using sum_le_sum hi

/-- The first two inclusion-exclusion terms suffice for the large vertices. -/
theorem few_large (A : PseudolineArrangement n) (s : Finset Plane) :
    2 * (∑ v ∈ s, A.mult v) ≤ 2 * n + s.card * (s.card - 1) := by
  let f := fun i => (s.filter fun v => v ∈ A.line i)
  have hd : (↑(univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint
      (fun i => (f i).offDiag) := by
    intro i _ j _ h
    refine disjoint_left.mpr fun p hp hq => ?_
    obtain ⟨hi, hj, hn⟩ := mem_offDiag.mp hp
    obtain ⟨ki, kj, _⟩ := mem_offDiag.mp hq
    exact hn (intersections A _ _ h ⟨(mem_filter.mp hi).2, (mem_filter.mp ki).2⟩
      ⟨(mem_filter.mp hj).2, (mem_filter.mp kj).2⟩)
  have hsub : (univ.biUnion fun i => (f i).offDiag) ⊆ s.offDiag := by
    intro p hp
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp hp
    exact offDiag_mono (filter_subset _ _) hi
  have hb := card_le_card hsub
  rw [card_biUnion hd, offDiag_card, ← Nat.mul_sub_one] at hb
  have hc : (∑ v ∈ s, A.mult v) = ∑ i, (f i).card :=
    sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun v i => v ∈ A.line i)
  rw [hc, mul_sum]
  calc
    _ ≤ ∑ i, (2 + (f i).offDiag.card) := by
      refine sum_le_sum fun i _ => ?_
      rw [offDiag_card]
      generalize (f i).card = m
      have : 3 * m ≤ 2 + m * m := by
        cases m with
        | zero => decide
        | succ k => nlinarith [Nat.le_mul_self k]
      omega
    _ ≤ _ := by rw [sum_add_distrib]; simpa [mul_comm] using Nat.add_le_add_left hb (2*n)

end IncidenceBoundAbovePseudolineArrangements
