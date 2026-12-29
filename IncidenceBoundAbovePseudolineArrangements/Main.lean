/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import IncidenceBoundAbovePseudolineArrangements.Limit
public import IncidenceBoundAbovePseudolineArrangements.Polygon

/-! # The two asymptotic incidence bounds for topological pseudolines -/

public section
namespace IncidenceBoundAbovePseudolineArrangements
open scoped Classical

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
  exact finite_conclusions exceptional

end IncidenceBoundAbovePseudolineArrangements
