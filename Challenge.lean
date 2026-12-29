/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Fintype.Fin
public import Mathlib.LinearAlgebra.Projectivization.Basic
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.Constructions

/-!
# Pseudolines in the real projective plane

Both projective spaces carry the quotient topology from nonzero real vectors.
The vertex set records actual points of the plane, including multiple crossings.
-/

@[expose] public section

namespace IncidenceBoundAbovePseudolineArrangements
open scoped Classical

/-- The real projective plane, with nonzero triples identified up to real rescaling. -/
abbrev Plane := Quotient (projectivizationSetoid ℝ ((ℝ × ℝ) × ℝ))

/-- The parameter circle in its real projective line model. On unit representatives
the double-angle map sends the antipodal pair of ±(x,y) to (x² − y², 2xy). -/
abbrev ParameterCircle := Quotient (projectivizationSetoid ℝ (ℝ × ℝ))

/-- A simple closed curve with connected complement. A continuous injection
from the compact parameter circle into the Hausdorff plane embeds its image. -/
def IsPseudoline (L : Set Plane) : Prop :=
  (∃ f : ParameterCircle → Plane, Continuous f ∧ Function.Injective f ∧ Set.range f = L) ∧
  IsConnected Lᶜ

/-- A topological crossing at p. In an open chart centred at p the two traces
are the two coordinate axes. The chart may be arbitrarily small. -/
def CrossAt (L M : Set Plane) (p : Plane) : Prop :=
  ∃ f : ℝ × ℝ → Plane, Topology.IsOpenEmbedding f ∧ f (0, 0) = p ∧
    ∀ u, (f u ∈ L ↔ u.2 = 0) ∧ (f u ∈ M ↔ u.1 = 0)

/-- A positive number of distinct pseudolines labelled by Fin n. Each pair meets
at just one point and crosses there. The finite vertex enumeration is exact. -/
structure PseudolineArrangement (n : ℕ) where
  positive : 1 ≤ n
  line : Fin n → Set Plane
  distinct : Function.Injective line
  curve : ∀ i, IsPseudoline (line i)
  meet : ∀ i j, i ≠ j → ∃ p, line i ∩ line j = {p} ∧ CrossAt (line i) (line j) p
  vertices : Finset Plane
  mem_vertices : ∀ p, p ∈ vertices ↔ ∃ i j, i ≠ j ∧ p ∈ line i ∧ p ∈ line j

namespace PseudolineArrangement

/-- Number of labels of curves containing the point v. -/
noncomputable def mult {n : ℕ} (A : PseudolineArrangement n) (v : Plane) : ℕ :=
  (Finset.univ.filter fun i => v ∈ A.line i).card

/-- Distinct vertices on the curve labelled i. -/
noncomputable def verticesOn {n : ℕ} (A : PseudolineArrangement n) (i : Fin n) : Finset Plane :=
  A.vertices.filter fun v => v ∈ A.line i

end PseudolineArrangement

/-- Counting incidences by lines and by vertices, the averaging bound on one
line, and the count of ordered pairs of distinct lines. -/
theorem incidence_counts {n : ℕ} (A : PseudolineArrangement n) :
    (∑ v ∈ A.vertices, A.mult v) = (∑ i, (A.verticesOn i).card) ∧
    (∃ i, (∑ v ∈ A.vertices, (A.mult v : ℝ)) / n ≤ ((A.verticesOn i).card : ℝ)) ∧
    (∑ v ∈ A.vertices, A.mult v * (A.mult v - 1)) = n * (n - 1) := by
  sorry

/-- The incidence estimate with the squared multiplicities above the inclusive
cutoff removed, followed by the strict incidence bound and line degree under
the cap. The contrapositive of the degree assertion uses the very same threshold. -/
theorem incidence_lower_large :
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
  sorry

end IncidenceBoundAbovePseudolineArrangements
