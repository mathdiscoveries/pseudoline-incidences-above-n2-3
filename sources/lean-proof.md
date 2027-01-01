# Proof map

The main namespace is `IncidenceBoundAbovePseudolineArrangements`.
In the table W denotes `PseudolineNOver3LowerBou.WiringDiagram` and P denotes
`PseudolineNOver3LowerBou`. Names of private lemmas refer to their source files.

## Finite proof of the local estimate

Use the two coordinates of a node of the sweep, the prefix length and
the sum of its slopes, both divided by n. The zero-based label i
has slope i/n, translating all the midpoint slopes by the same constant. Replace the indicator functions of
the k classes by k + 1 piecewise linear hat functions of the slope.
They are nonnegative and sum to one. A signed sum over pairs in a block
is a sum of half-determinants of diagonal differences of prefix sums. A discrete
Green identity controls the error when we substitute affine approximations.

A grid of scale N has (N+1)² nodes. The scale can depend on the diagram,
but its upper bound depends only on the number of weights, their Lipschitz
bound and the tolerance. For a cutoff M with MN ≤ n, mask the heights in
a block of size greater than M. This removes its pairs from the calculation.
The additional variation over time costs at most twice the total multiplicity
of those blocks after summation over the grid. At adjacent heights where
the mask changes, the relevant rise is zero. For N ≥ 1, N ≤ n and omitted multiplicity at most 2n,
the total edge bound in `exists_cells` is 6n + 6Nn and the shift bound is 8NMn.

Use β + F as the pair kernel. The determinant estimate makes the affine
contribution nonpositive on a good cell. Nearby slopes control the loss from
taking absolute values of the signed pair counts. On a bad cell split into
nearby slopes and pairs whose slope difference is at least ρ. Bound the latter
by the weighted area divided by ρ, with the factor for ordered pairs.
For the reverse estimate, assign the phases independently according to the hat
weights, apply the local inequality and average. Only finite sums are involved.
With any desired positive error fixed, choose the slope mesh, ρ and the
affine tolerance, obtain the uniform bound on N and finally take M = ⌊δn⌋
for sufficiently small fixed δ > 0.

The resulting estimate counts only retained crossings. Extending it to all
crossings subtracts the square of each omitted multiplicity. For omitted
r ≥ 3 the remaining contribution β(r(r−1)−r²) + 0.126(3−r) − r is
nonpositive. This is where the sign of the correction matters.

## Correspondence

| Written argument | Lean result or replacement |
| --- | --- |
| Setting, counts and averaging | `incidence_counts` in Counting.lean. `Sanity.vertex_enumeration` constructs the finite vertex set from the pairwise meeting condition. |
| §0.1 wiring | Replaced by `coords`, `to_loop`, `PseudolineArrangement.loops`, P.lineAtInfinityTheorem, P.wiringIncidence_of_lineAtInfinity and `PseudolineArrangement.wiring`. For nonpencils the last transfers every real function of the multiplicity under summation. Its proof uses the incidence data, without constructing an isomorphism of drawings. Pencils are handled in `exceptional`. |
| §0.2 Euler count | Replaced by W.step_down and W.sum_deficit in Descents.lean. The bound is −n. Reversing the block creates r−1 adjacent descents inside and loses at most two outside. The linear error is absorbed in `combine`. |
| §0.3 Bonferroni | `few_large` gives twice the bound for any finite set of points. `PseudolineArrangement.sum_mult_le` weakens q(q−1) to q². |
| §0 limiting masses | `PseudolineArrangement.fraction_antitone`, `PseudolineArrangement.sum_fraction_le` and `profile_mass`. The last proves summability, mass at most one and comparison of the two series. `profile_bounds` gives mⱼ ≤ 1/(j+1) and S ≤ m₀ ≤ 1 in zero-based indexing. |
| §0.4 and §1, boundary and polygon paths | Replaced by W.below, W.rise_nonneg, W.rise_le, W.near_node and W.cell_size_le. The grid uses nodes of the sweep, with no limiting boundary domain. P.exists_goodAt in Scale.lean uses Mathlib’s almost everywhere differentiability for Lipschitz functions. |
| §1 parallelograms, (1.1) and (1.2) | Replaced by W.sum_offDiag_block, W.sum_quad and W.pairing_one_slope. Pairs are counted once in each order. W.sum_hatWeight gives the partition on wire labels. |
| §1 gradient estimate (1.3), §2 subsequence | Replaced by W.abs_below_node_le, P.exists_affine_scale and W.exists_affine_cells. A Lipschitz extension, compactness and differentiability give affine approximations at a bounded scale, for coefficients bounded by 1 and Lipschitz in slope. There is no assertion of weak Sobolev convergence here. The remark on exponent 2 concerns only the size of an upper bound. No step uses it and it is not formalized. |
| §2 pair measures and §2.1 absolute continuity | Replaced by W.sum_near_le, W.sum_one_le, W.kernel_sum_le and W.cell_size_le. The estimates bound nearby ordered pairs and control bad cells using slope area. |
| §2 small and large, §§2.2–2.3 decomposition and support | Replaced by `count_big` in Estimate.lean and W.lost_sum, W.sum_edgeCost_le, W.sum_shiftCost_le and W.exists_cells in Cells.lean. A fixed fractional cutoff and zero weights for omitted crossings replace the limit polygons and the support argument. |
| §2.4 mass and diagonal | Replaced by W.sum_mult_mul_pred, `charge_bound` and `combine` for the total, W.sum_defect_le and P.sum_cells_near for the error from overlapping hat supports. These give finite error bounds instead of (2.1) and (2.2). |
| §3 Lemma 1, integration by parts (3.1), blow-up and (3.2) | Replaced by P.abs_sum_cutoff_quad_le, W.abs_cut_green, W.cell_estimate, W.exists_cells and W.exists_angles. The determinant approximation here is for weighted signed pair sums on good cells with explicit errors. W.abs_sum_pairing_le and W.sum_defect_le control the comparison with unsigned sums. |
| §4, normalization and r ≥ 6 | Harmonic.rotate and Harmonic.energy_nonneg in Energy.lean. |
| §4, r = 2 | Harmonic.pair_energy uses the recurrence of the real parts and Harmonic.doubleQ_pos. Equality is characterized by real part −1 of the relative phase. |
| §4, r = 3 | Harmonic.newton3 and Harmonic.triple_energy replace the separate modulus identities by an expansion of the weighted excess after normalizing the product to one. Harmonic.cubic_pos replaces the derivative estimate, with its printed value −1.27995809550336, by comparison with the chord. Harmonic.endpoint_pos proves positivity on three intervals. The certificates for doubleQ and endpoint use the Bernstein method. The alternative root counts are unnecessary. |
| §4, r = 4 | Harmonic.newton4 and Harmonic.quad_energy. The latter replaces the bound on the elementary symmetric sum by also disposing of the case where the second power sum has modulus at least 2. Its final linear arithmetic replaces the evaluation of the bracket as 0.03251089. |
| §4, r = 5 | Harmonic.newton5 and Harmonic.quint_energy. The quadratic discriminant calculation is replaced by completing a square in Medium.lean. |
| §4, Lemma 2 and (4.1) | Harmonic.local_energy and Harmonic.local_inequality. The former multiplies the weights by 1000000. The latter uses the original scale. |
| §5, (5.2) | Replaced by Harmonic.balanced. Minimize over tuples preserving all determinants. Subtract a multiple of the conjugate and rescale. A quadratic length bound forces the complex moment to vanish, including in the nonspanning case. |
| §5, Fourier expansion | Harmonic.chord_coeff and Harmonic.chord_series compute the half-chord series on the circle of period π. Harmonic.spectrum_series shifts it. Harmonic.spectrum_zero gives zero at 0 and Harmonic.spectrum_negative proves strict negativity outside 0 and ±1. Harmonic.gram and Harmonic.nonpositive in Determinant.lean handle the squared sums and first modes. |
| §5, Lemma 3 | Harmonic.area_phase and Harmonic.determinant_inequality, using unit complex numbers for doubled angles and complex coordinates for vectors. |
| §6 small vertices, (6.1), simultaneous angles | Replaced by P.le_average, W.block_bound and W.le_sum_kernel. The lower bound uses βr(r−1) + 0.126(3−r) − r at every retained crossing. |
| §6 integration, (6.2), removing the angular error | Replaced by W.exists_angles, P.sum_kernel_le and P.truncated_wiring in CellSum.lean and Surplus.lean. Phases are chosen separately on finitely many cells. The sum of retained charges is at most ηn² for any η > 0 and the resulting δ > 0, when n ≥ 3, δn ≥ 2, and crossings larger than ⌊δn⌋ have total multiplicity at most 2n. |
| §6 final incidence comparison and Theorem A | `exceptional` gives the uniform finite estimate. `limit_bound` uses `top_sum` through `majorize` and `profile_mass` to prove Theorem A with zero-based ranks, even allowing pencils. |
| §7, subsequences and pencils | extract_profile and counterprofile. Failure of ExceptionalEstimate produces a non-pencil sequence of increasing lower bounds on size with a strict violation of Theorem A. |
| §7, finite statements | finite_conclusions derives both parts and the contrapositive from ExceptionalEstimate. The uniform bound q on the number of exceptional vertices replaces the limit of the cutoff sum. cutoff_loss bounds the discarded square sum by εn times the selected multiplicity sum. high_degree gives the requested ceiling from the strict incidence bound when n ≥ 200000. beta_margin checks the sharper numerical comparison in the text. |
| §8 regular m-gon geometry, m ≥ 3 | `Polygon.tangent`, `exchange`, `axis_unique`, `sides_on_axis`, `point`, `unique`, `side_axis`, `centre` and `centre_incidence` use the homogeneous equations in Polygon.lean. The index z gives the unit normal and the reflection w ↦ a conj w exchanges normals z and u for a = zu. Distinct axes meet only at the centre. Off the centre a side and an axis determine the other normal, allowing repetition. The diagonal has a = z² and the axis fixes z. |
| §8 counts and asymptotic test, m ≥ 3 | `Polygon.polygon_counts` counts the roots, diagonal pairs and nondiagonal unordered pairs. `Polygon.polygon_incidences` simplifies the sum with contributions m, 2 and 3 for the centre and each diagonal and nondiagonal pair respectively. `Polygon.polygon_limit` gives 3/8. This coordinate calculation replaces the example without packaging it as a separate topological arrangement. Bounded numerical experiments are outside the proof. |
