# Formalization status

Both compared theorems have unconditional Lean proofs. There are no remaining
barriers and no external hypotheses. The proof adapts the wiring and grid
arguments of Hughes (doi:10.5281/zenodo.25715564), including the port of
Álvaro Begué’s schoenflies-lean (05a43d2). For the wiring theorem see
Goodman (1980), as cited in Felsner and Goodman, Theorem 5.1.4. De Borbon
(arXiv:2610.09826) motivates the doubled directions. See the README for
the full antecedent list.

| Declaration | Proof module |
| --- | --- |
| `incidence_counts` | `Counting` |
| `incidence_lower_large` | `Main` |

The proved library has zero placeholders and uses no native decision procedure.
`Verify.lean` lists the two compared declarations below along with supporting declarations.

- `IncidenceBoundAbovePseudolineArrangements.incidence_counts`
- `IncidenceBoundAbovePseudolineArrangements.incidence_lower_large`

For each of these two the output consists of `propext`, `Classical.choice` and `Quot.sound`.
The separate comparison statements in `Challenge.lean` have placeholder proofs.
The general degree conjecture without a multiplicity cap remains open.
