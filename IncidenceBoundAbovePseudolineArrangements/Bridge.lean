/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import IncidenceBoundAbovePseudolineArrangements.Coordinates
public import IncidenceBoundAbovePseudolineArrangements.Wiring.Wires
public import IncidenceBoundAbovePseudolineArrangements.Wiring.Sequences
public import IncidenceBoundAbovePseudolineArrangements.Wiring.OneStep

/-! # The multiplicity distribution of a wiring diagram
In a nonpencil the topological wiring construction preserves the entire
multiset of multiplicities. We use this for functions with a cutoff.
-/

public section
namespace IncidenceBoundAbovePseudolineArrangements.PseudolineArrangement
open Finset
open PseudolineNOver3LowerBou (WiringDiagram)
open scoped Classical

theorem wiring {n : ℕ} (A : PseudolineArrangement n) (ha : ¬ ∃ p, ∀ i, p ∈ A.line i) :
    ∃ W : WiringDiagram n, ∀ F : ℕ → ℝ,
      ∑ v ∈ A.vertices, F (A.mult v) = ∑ s ∈ range W.len, F (W.mult s) := by
  have h := PseudolineNOver3LowerBou.wiringIncidence_of_lineAtInfinity (by
    intro m B hm
    obtain ⟨L, hL, hv, hm'⟩ := PseudolineNOver3LowerBou.lineAtInfinityTheorem m B hm
    exact ⟨⟨L,hL,hv,hm'⟩⟩)
  obtain ⟨W,σ,u,hu,hinj⟩ := h n A.loops (fun ⟨p,hp⟩ => ha ⟨coords.symm p,hp⟩)
  let v := coords.symm ∘ u
  have hv : ∀ s < W.len, ∀ i, σ i ∈ W.block s → v s ∈ A.line i := hu
  have hvinj : Set.InjOn v (range W.len : Finset ℕ) := by
    intro s hs t ht hst
    exact hinj s (mem_range.1 hs) t (mem_range.1 ht) (coords.symm.injective hst)
  have uniq : ∀ i j, i ≠ j → ∀ p ∈ A.line i, p ∈ A.line j →
      ∃ s < W.len, σ i ∈ W.block s ∧ σ j ∈ W.block s ∧ p = v s := by
    intro i j hij p hi hj
    obtain ⟨s, hs, h1, h2⟩ := W.exists_block (σ.injective.ne hij)
    obtain ⟨q, hq, -⟩ := A.meet i j hij
    have e1 : p ∈ ({q} : Set Plane) := hq ▸ ⟨hi, hj⟩
    have e2 : v s ∈ ({q} : Set Plane) := hq ▸ ⟨hv s hs i h1, hv s hs j h2⟩
    exact ⟨s, hs, h1, h2, e1.trans e2.symm⟩
  have two : ∀ s < W.len, ∀ a, ∃ j, σ j ∈ W.block s ∧ j ≠ a := by
    intro s hs a
    have h1 : 1 < (W.block s).card := by rw [W.card_block]; exact W.two_le_mult hs
    obtain ⟨j, hj, hja⟩ := exists_mem_ne h1 (σ a)
    refine ⟨σ.symm j, by simpa using hj, fun h => hja ?_⟩
    rw [← h]; simp
  have hon : ∀ s < W.len, ∀ i, v s ∈ A.line i ↔ σ i ∈ W.block s := by
    refine fun s hs i => ⟨fun hi => ?_, hv s hs i⟩
    obtain ⟨j, hj, hji⟩ := two s hs i
    obtain ⟨t, ht, h1, -, h3⟩ := uniq i j hji.symm _ hi (hv s hs j hj)
    have := hvinj (mem_coe.2 (mem_range.2 hs)) (mem_coe.2 (mem_range.2 ht)) h3
    rwa [this]
  have hvert : ↑A.vertices = v '' (range W.len : Finset ℕ) := by
    ext p
    rw [mem_coe, A.mem_vertices]
    constructor
    · rintro ⟨i, j, hij, hi, hj⟩
      obtain ⟨s, hs, -, -, h3⟩ := uniq i j hij p hi hj
      exact ⟨s, mem_coe.2 (mem_range.2 hs), h3.symm⟩
    · rintro ⟨s, hs, rfl⟩
      have hs := mem_range.1 (mem_coe.1 hs)
      obtain ⟨a, -⟩ := two s hs (σ.symm (W.lo s))
      obtain ⟨i, hi, -⟩ := two s hs a
      obtain ⟨j, hj, hji⟩ := two s hs i
      exact ⟨i, j, hji.symm, hv s hs i hi, hv s hs j hj⟩
  have hmult : ∀ s < W.len, A.mult (v s) = W.mult s := by
    intro s hs
    rw [mult, ← W.card_block, ← card_map σ.toEmbedding]
    congr 1
    ext i
    simp only [mem_map, mem_filter, mem_univ, true_and, hon s hs]
    constructor
    · rintro ⟨j, hj, rfl⟩; exact hj
    · exact fun hi => ⟨σ.symm i, by simpa using hi, by simp⟩
  refine ⟨W,fun F => ?_⟩
  have hset : A.vertices = (range W.len).image v := coe_injective (by rw [coe_image,hvert])
  rw [hset, sum_image hvinj]
  exact sum_congr rfl fun s hs => congrArg F (hmult s (mem_range.mp hs))

end IncidenceBoundAbovePseudolineArrangements.PseudolineArrangement
