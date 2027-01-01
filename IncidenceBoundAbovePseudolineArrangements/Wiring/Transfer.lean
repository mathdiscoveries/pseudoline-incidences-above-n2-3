/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import IncidenceBoundAbovePseudolineArrangements.Wiring.Order
public import IncidenceBoundAbovePseudolineArrangements.Wiring.Counting
/-! # The incidence form of the wiring theorem, stated for arrangements that are not pencils -/

public section

namespace PseudolineNOver3LowerBou

open Finset WiringDiagram

/-- Incidence form of the wiring theorem. Every arrangement that is not a
pencil has a wiring diagram `W`, a numbering `σ` of the pseudolines in the order of the wires and
distinct points `v s`, one for each crossing `s` of `W`, such that every pseudoline whose wire takes
part in crossing `s` passes through `v s`. No homeomorphism is asked for. -/
@[expose] def WiringIncidence : Prop :=
  ∀ (n : ℕ) (A : PseudolineArrangement n), ¬ A.IsPencil →
    ∃ (W : WiringDiagram n) (σ : Equiv.Perm (Fin n)) (v : ℕ → RP2),
      (∀ s < W.len, ∀ i, σ i ∈ W.block s → v s ∈ A.curve i) ∧
        ∀ s < W.len, ∀ t < W.len, v s = v t → s = t
end PseudolineNOver3LowerBou
