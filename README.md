# Pseudoline incidences above n²/3

Let I count incidences between the n pseudolines of a real projective
arrangement and their vertices. Write r for the multiplicity at a vertex.
The curves may be nonstretchable. Put c = 89828723/268125000.

- For every real ε in (0,1), for all sufficiently large n depending only
  on ε, **I ≥ c(n² − Σ r²) − εn²**, summing over exactly the vertices
  with r ≥ εn. This includes pencils.
- For all sufficiently large n, if every r ≤ n/200, then
  **I > (1/3 + 1/100000)n²** and some pseudoline has at least
  ⌈n/3⌉ + 1 vertices. At the same threshold, if all pseudolines have
  at most ⌈n/3⌉ vertices, some r exceeds n/200.

The proof gives existence of both size thresholds. The unrestricted
degree question for nonpencils is open.

## Lean 4

Use Lean and Mathlib v4.35.0. Run `lake build` and
`lake build IncidenceBoundAbovePseudolineArrangements.Verify`.
The statements in `Challenge.lean` have placeholders for comparison.
`Solution.lean` imports the proved library. The two compared theorems in
namespace `IncidenceBoundAbovePseudolineArrangements` are

- `incidence_counts` in `Counting.lean`, proving for n ≥ 1 the incidence
  double count, the averaging bound I/n on some line and Σ r(r−1) = n(n−1).
- `incidence_lower_large` in `Main.lean`, proving both estimates above,
  the line degree assertion and its contrapositive.

Both proofs are unconditional. The only axioms reported by `Verify.lean`
for these two declarations are `propext`, `Classical.choice` and `Quot.sound`.
`Sanity.lean` includes straight line arrangements in general position and
pencils. See [the proof map](sources/lean-proof.md) for the finite grid
argument, the harmonic inequalities and the deduction of the sequence bound.

## Reused Lean proofs

Tyler B. Hughes, *A Uniform Surplus Above n²/3 Incidences for Low-Multiplicity Pseudoline Arrangements*,
[published paper](https://doi.org/10.5281/zenodo.25715564) (Apache-2.0).
Tyler B. Hughes (doi:10.5281/zenodo.25715564) already proved a surplus and the resulting degree bound for nonpencils of size at least three under an unspecified fractional cap. Here the squared correction covers all arrangements for sufficiently large sizes, and the cap and surplus are explicit.
The `Wiring` directory adapts the projective topology, sweep, finite Green
identity, approximation by affine maps and grid estimates. The changes
include the mask for large crossings, its edge cost, the phase kernel,
the descent argument and the cutoff choice. The coordinate and incidence
transfers in `Coordinates` and `Bridge` also adapt proofs from that library.

Álvaro Begué, [schoenflies-lean](https://github.com/alonamaloh/schoenflies-lean),
commit `05a43d2` (Apache-2.0). The 128 modules under
`IncidenceBoundAbovePseudolineArrangements/Schoenflies` come through the
above Lean port. They provide the Jordan curve and Jordan–Schoenflies
results used in the topological construction. The subdirectory includes
the upstream license and a notice describing the changes.

## Authorship

Tyler B. Hughes operated the automated workflow and oversees release decisions.
Generated and checked by AI systems. No human mathematician has yet refereed the proof.

## Prior work and antecedents

- Álvaro Begué, [schoenflies-lean](https://github.com/alonamaloh/schoenflies-lean). The port of the Jordan curve and Jordan–Schoenflies proofs supplies Schoenflies.jordan_curve_theorem and Schoenflies.jordan_schoenflies_of_homeomorph for the topology used in lineAtInfinityTheorem.
- Stefan Felsner, Jacob E. Goodman, [Pseudoline arrangements](https://www.csun.edu/~ctoth/Handbook/chap5.pdf). Theorem 5.1.4 gives a wiring representation. PseudolineArrangement.wiring uses the incidence data constructed for nonpencils by wiringIncidence_of_lineAtInfinity.
- Jacob E. Goodman, [Proof of a conjecture of Burr, Grünbaum, and Sloane](https://www.sciencedirect.com/science/article/pii/0012365X80900965). Wiring representation as quoted in Felsner and Goodman, Theorem 5.1.4. Only the abstract of the original article was read.
- Zeye Han, [A Note on the Weak Dirac Conjecture](https://arxiv.org/abs/1701.06266). Theorem 9 gives the dual integer degree conclusion for nonconcurrent real straight lines. incidence_lower_large proves the degree conclusion for sufficiently large pseudoline arrangements under the n/200 cap by averaging. Alternate identifier 10.37236/6688.
- Frank de Zeeuw, [Spanned lines and Langer's inequality](https://arxiv.org/abs/1802.08015). At least n(n + 3)/3 incidences over the complex numbers when at most 2n/3 points are collinear. It applies to straight lines.
- Adrian Langer, [Logarithmic orbifold Euler numbers of surfaces with applications](https://arxiv.org/abs/math/0012180). Proposition 11.3.1 gives at least n²/3 + n incidences for n ≥ 3 distinct complex projective lines if no point lies on more than 2n/3 of them. By averaging, some line then contains at least ⌈n/3⌉ + 1 vertices. The theorem incidence_lower_large proves this degree bound by a different argument for all sufficiently large arrangements of n pseudolines in the real projective plane with every vertex of multiplicity at most n/200.
- Adrian Dumitrescu, [The Dirac–Goodman–Pollack Conjecture](https://arxiv.org/abs/2204.06101). Theorem 8 gives a pseudoline with at least n/845 vertices for sufficiently large nontrivial arrangements. Also published as doi:10.1007/s00454-023-00487-z.
- Piotr Pokora, [Hirzebruch-type inequalities viewed as tools in combinatorics](https://doi.org/10.37236/8335). Theorem 3 states Melchior’s inequality for nonconcurrent real projective lines. WiringDiagram.sum_deficit replaces this step in the incidence argument. Alternate identifier arXiv:1808.09167.
- Eberhard Melchior, [Über Vielseite der projektiven Ebene](https://zbmath.org/0025.09105). Real line inequality as quoted in Pokora, Theorem 3. Only reviews of the original were read. The descent count here allows a linear error.
- Lawrence Craig Evans, Ronald F. Gariepy, [Measure Theory and Fine Properties of Functions](https://doi.org/10.1201/b18333). Theorem 6.2 (§6.1.2) gives the Sobolev differentiability used in §0 fact 4 and §3 Lemma 1 of [the written proof](sources/proof.md). In Lean, the proof of `exists_affine_scale` replaces this step with almost everywhere differentiability of Lipschitz maps.
- Alberto P. Calderón, Antoni Zygmund, [Local properties of solutions of elliptic partial differential equations](https://doi.org/10.4064/sm-20-2-181-225). The original proof of the local law uses Calderón–Zygmund differentiability as quoted in Evans and Gariepy, Theorem 6.2. The original article was not read. In Lean, the proof of `exists_affine_scale` replaces this Sobolev step with almost everywhere differentiability of Lipschitz maps.
- Ben D. Lund, George B. Purdy, Justin W. Smith, [A Pseudoline Counterexample to the Strong Dirac Conjecture](https://arxiv.org/abs/1202.3110). Examples of pseudoline arrangements with an upper bound on the largest line degree. Also published as doi:10.37236/4015.
- Igor Shnurnikov, [On the number of regions and multiplicities of vertices in plane arrangements](https://arxiv.org/abs/1203.1296). Theorem 3 gives a linear inequality in the vertex counts. See also the published version doi:10.1007/s00454-015-9744-4 with a different multiplicity restriction.
- Michael S. Payne, David R. Wood, [Progress on Dirac's Conjecture](https://arxiv.org/abs/1207.3594). Theorem 4 concerns incidences of real points with their spanned lines. Also published as doi:10.37236/3722.
- Jürgen Bokowski, Piotr Pokora, [On the Sylvester-Gallai and the orchard problem for pseudoline arrangements](https://arxiv.org/abs/1607.05864). Small configurations of pseudolines and triple points.
- Hoang-Ha Pham, Tien-Cuong Phi, [A new progress on Weak Dirac conjecture](https://arxiv.org/abs/1607.08398). Row C8 of the search log quotes the degree bound as printed. The proof uses n ≥ 5 for the bound n/26 + 2 on the maximum degree of a noncollinear real point set. The three vertices of a triangle each have degree 2, below 2 + 3/26.
- Duncan Dauvergne, [The Archimedean limit of random sorting networks](https://arxiv.org/abs/1802.08934). Trajectory limits in random sorting networks.
- David Geis, [Combinatorics of free and simplicial line arrangements](https://arxiv.org/abs/1809.09362). Ordinary crossings and real roots of characteristic polynomials.
- Rutger Campbell, Matthew E. Kroeker, Ben Lund, [Characterizing real-representable matroids with large average hyperplane-size](https://arxiv.org/abs/2410.05513). Average flat sizes in representable matroids.
- Martin de Borbon, Dmitri Panov, [A Miyaoka-Yau inequality for hyperplane arrangements in $\mathbb{CP}^n$](https://arxiv.org/abs/2411.09573). The proof of the semistable cone inequality uses parabolic bundles. Conjecture 7.42 concerns an extension to pseudolines.
- Martin de Borbon, Dmitri Panov, [The Hirzebruch quadratic form of a hyperplane arrangement and flat logarithmic connections](https://arxiv.org/abs/2601.15430). Under strict nonconcentration, a balanced Hermitian metric makes the unit normals a tight frame. The authors sum squared absolute inner products to obtain the incidence inequality in Corollary 4.1.
- Matthew E. Kroeker, Ben Lund, [Ordinary lines, point degrees, and matroid density](https://arxiv.org/abs/2610.21415). Point degrees for complex point sets.
- Omer Angel, Alexander E. Holroyd, Dan Romik, Bálint Virág, [Random Sorting Networks](https://arxiv.org/abs/math/0609538). Probabilistic limits for sorting networks.
- József Beck, [On the lattice property of the plane and some problems of Dirac, Motzkin and Erdős in combinatorial geometry](https://doi.org/10.1007/bf02579184). Connecting lines and degrees in Euclidean point sets.
- Endre Szemerédi, William T. Trotter, [Extremal problems in discrete geometry](https://doi.org/10.1007/bf02579194). An upper incidence estimate for Euclidean points and lines.

- Martin de Borbon, [Point-balanced arrangements in the real projective plane and the Hirzebruch property](https://arxiv.org/abs/2610.09826). The doubled angles in Proposition 3.1 motivate the doubled directions in `Harmonic.phase`. The angles here may coincide.

Note: `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from the audited source file to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, and `source_sha256` is the digest of the source file before reader-copy edits. A Lean file whose comments changed after an earlier audit, with its Lean code unchanged, also carries its digest at that audit. `per_file_sha256` in `receipt.json` lists only Lean files, as shipped; for the other files named in `READER_CHECKSUMS.json`, that list is the source.
