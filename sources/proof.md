# Proof

Notation is that of `target.md`. Constants used throughout:

- a = 63/1000, h = 43/125,
- (c₁,…,c₆) = (1 − a/25, (7/8 − h)a, 0, a/8, a/25, ha). All are ≥ 0, Σ c_k = 1 + a, and c₂ = 0.531a.
- F(u) = Σ_{k=1}^{6} c_k cos 2ku, so F(0) = 1 + a.
- β = Σ_{k} c_k/(4k² − 1) = −Σ_k c_k/(1 − 4k²). Exact arithmetic gives β = c = 89828723/268125000.

Lines marked **[exact]** are finite rational computations; `verify.py` carries
them out in exact arithmetic and tests each numerical comparison as it is printed
on such a line. Nothing in the proof rests on a floating-point computation.

An arrangement whose pseudolines all pass through one point is called a *pencil*.

**Theorem A.** Take arrangements that are not pencils, with n → ∞. Let
r_1 ≥ r_2 ≥ … be the multiplicities of the vertices (r_j = 0 if there are fewer
than j vertices). Suppose r_j/n → m_j for every j and I/n² → L. Put S = Σ_j m_j².
Then L ≥ c(1 − S).

Sections 1–6 prove Theorem A. Section 7 deduces (a) and (b).

---

## 0. Standard facts used

1. **Wiring diagrams** (Goodman 1980; Felsner–Goodman, *Handbook of Discrete and
   Computational Geometry*, ch. 5). Every arrangement is isomorphic to a wiring
   diagram. So the pseudolines can be labelled 1,…,n so that there are
   permutations π_0 = (1,…,n), π_1, …, π_M = (n,…,1), one step per vertex, where
   π_i arises from π_{i−1} by reversing a block of consecutive entries, and that
   block consists exactly of the labels of the pseudolines through the i-th
   vertex. Each pair crosses exactly once, so each block is increasing before it
   is reversed and decreasing afterwards.
2. **Melchior's inequality for pseudolines.** If the arrangement is not a
   pencil, Σ_v (3 − r_v) ≥ 3. *Proof.* Every pseudoline has at least two
   vertices (if one had a single vertex, all others would cross it there). So it
   is cut into as many edges as it has vertices, and E = Σ r_v. The faces are
   discs, and each has at least 3 sides: a two-sided face would give two
   pseudolines meeting twice, or be bounded by one whole pseudoline, whose
   complement is a disc that every other pseudoline enters. So 2E ≥ 3Φ, where Φ
   is the number of faces, and V − E + Φ = 1. Hence 3 = 3V − 3E + 3Φ ≤ 3V − E. ∎
3. **Few large vertices.** For every q, Σ_{j≤q} r_j ≤ n + q(q−1)/2. Two vertices
   share at most one pseudoline, so this is the Bonferroni inequality
   n ≥ Σ_{j≤q} r_j − C(q,2).
4. **L^{p*}-differentiability** (Calderón–Zygmund; Evans–Gariepy, *Measure Theory
   and Fine Properties of Functions*, §6.1). If u ∈ W^{1,p}_loc(ℝ²), 1 ≤ p < 2,
   then for a.e. x₀,
   (⨍_{B_ρ(x₀)} |u(x) − u(x₀) − ∇u(x₀)·(x−x₀)|^{p*} dx)^{1/p*} = o(ρ), with
   p* = 2p/(2−p).

From fact 3 with q fixed, Σ_{j≤q} m_j ≤ 1. Hence Σ_j m_j ≤ 1, m_j ≤ 1/j and
S ≤ m_1 ≤ 1.

---

## 1. The tiling

Put t_j = (j − 1/2)/n and w_j = (1, t_j)/n. To a permutation π attach the
polygonal path from the origin with successive steps w_{π(1)}, …, w_{π(n)}. It
is the graph of a function on [0,1]. Let f_i be the function of π_i. Exactly,

f_0(m/n) = Σ_{j≤m} (j−1/2)/n² = (m/n)²/2,  f_M(m/n) = m/n − (m/n)²/2.

Let Ẑ = {x²/2 ≤ y ≤ x − x²/2, 0 ≤ x ≤ 1} and Zⁿ = {f_0 ≤ y ≤ f_M}. As f_0
interpolates a convex function and f_M a concave one, Zⁿ ⊂ Ẑ, and f_0, f_M
converge uniformly to the two boundary curves. Let Ω be the interior of Ẑ.
Every compact subset of Ω lies in int Zⁿ for large n.

**Polygons.** At step i the block l_1 < … < l_r is replaced by its reverse. The
two paths agree outside the block. Inside it the first has increasing slopes and
the second decreasing slopes. So f_{i−1} ≤ f_i, and the region between them is a
translate Z_v of the convex polygon Σ_s [0, w_{l_s}]. Therefore the polygons
Z_v, one for each vertex, have disjoint interiors and fill Zⁿ exactly. Also
diam Z_v ≤ √2·r_v/n.

**Parallelograms.** Reverse each block by successive adjacent transpositions of
increasing pairs. The same argument tiles Z_v by parallelograms T_{jl}, one for
each pair j < l of pseudolines through v, each a translate of [0,w_j] + [0,w_l],
with area det(w_j,w_l) = (t_l − t_j)/n². So all T_{jl}, 1 ≤ j < l ≤ n, tile Zⁿ.

**Classes and counting functions.** Fix k ≥ 2 and let
A_a = {j : (a−1)/k ≤ t_j < a/k}, a = 1,…,k. Let a(j) be the class of j. At the
point with abscissa (m+θ)/n, 0 ≤ θ ≤ 1, on the path of π, set

u_aⁿ = (1/n)(#{i ≤ m : π(i) ∈ A_a} + θ·1[π(m+1) ∈ A_a]).

On T_{jl} = {q + σw_j + τw_l : 0 ≤ σ,τ ≤ 1} the formula

u_aⁿ = u_aⁿ(q) + (σ·1[j ∈ A_a] + τ·1[l ∈ A_a])/n  (1.1)

agrees with the path definition on the lower and on the upper pair of sides.
Adding the tiles one at a time, we see that u_aⁿ is a well-defined continuous
piecewise affine function on Zⁿ with values in [0,1].

**Jacobians.** Write J(f,g) = det(∇f,∇g). On T_{jl} we have
dx∧dy = det(w_j,w_l) dσ∧dτ with positive determinant. By (1.1), for a < b, J(u_aⁿ,u_bⁿ)
vanishes on T_{jl} unless j ∈ A_a, l ∈ A_b (j ∈ A_b, l ∈ A_a is impossible for
j < l; in every other case one of the two functions is constant on the tile). In
that case it is a positive constant with

∫_{T_{jl}} J(u_aⁿ,u_bⁿ) dx dy = 1/n².  (1.2)

**Gradient bound.** With δ = t_l − t_j, |∇σ| ≤ |w_l|/det(w_j,w_l) ≤ √2·n/δ, and
the same for τ. So |∇u_aⁿ| ≤ 2√2/δ on T_{jl}, which has area δ/n². Hence

∫_{Zⁿ} |∇u_aⁿ|^{3/2} ≤ (2√2)^{3/2} n^{−2} Σ_{j<l} (t_l − t_j)^{−1/2}
 ≤ (2√2)^{3/2} · (1/n) Σ_{d=1}^{n} (d/n)^{−1/2} ≤ 2(2√2)^{3/2}.  (1.3)

(With exponent 2 in place of 3/2 the same estimate, summed over all pairs, gives only
the upper bound 8n^{−2} Σ_{j<l} (t_l − t_j)^{−1} = 8(1/2 + 1/3 + … + 1/n), which grows
like log n. This is a statement about the bound, not about the integral itself. The
bound (1.3) does not depend on n, and that is why weak continuity of Jacobians is
proved below with exponent 3/2.)

---

## 2. Limits

**Pair measures.** For j < l let U_{jl} be the uniform probability measure on
T_{jl}. For a ≤ b put

λⁿ_{ab} = n^{−2} Σ_{j<l, j∈A_a, l∈A_b} U_{jl},  λⁿ = Σ_{a≤b} λⁿ_{ab}.

By (1.2), λⁿ_{ab} = J(u_aⁿ,u_bⁿ) dx dy for a < b. The mass of λⁿ is (n−1)/(2n).

**Small and large vertices.** Let q_n = ⌊n^{1/3}⌋. Call the q_n vertices of
largest multiplicity *large*, all other vertices *small*. (If there are fewer
than q_n vertices, all are large.) By fact 3, a small vertex has
r_v/n ≤ r_{q_n}/n ≤ 1/q_n + q_n/n → 0. So the polygons of small vertices have
diameters tending to 0 uniformly. Let μⁿ_{ab} be the part of λⁿ_{ab} coming from
pairs that meet at small vertices, and κⁿ_{j,ab} the part from the j-th largest
vertex. Let Z_{(j)}ⁿ be the polygon of that vertex (a point, if there is none).

**Subsequence.** Pass to a subsequence such that, for every k, all a ≤ b ≤ k and
all j: λⁿ_{ab}, μⁿ_{ab}, κⁿ_{j,ab} converge weakly-* on Ẑ to λ_{ab}, μ_{ab},
κ_{j,ab}; Z_{(j)}ⁿ → K_j in Hausdorff distance (K_j compact, convex); and
u_aⁿ ⇀ u_a weakly in W^{1,3/2}_loc(Ω), by (1.3). By Rellich's theorem and
0 ≤ u_aⁿ ≤ 1, also u_aⁿ → u_a in L³_loc(Ω). Let λ = Σ λ_{ab} and K = ∪_j K_j.

**2.1. λ is absolutely continuous.** Fix η > 0. The part of λⁿ from pairs with
t_l − t_j ≥ η has density at most 1/η, since T_{jl} carries mass n^{−2} on area
(t_l − t_j)/n² and the tiles do not overlap. The other pairs number at most ηn²
and have mass at most η. So for a compact Lebesgue-null set N and every
relatively open O ⊃ N, λ(N) ≤ lim inf λⁿ(O) ≤ |O|/η + η. Let |O| → 0 and then
η → 0: λ(N) = 0. By inner regularity λ ≪ Lebesgue. All of μ_{ab}, κ_{j,ab},
λ_{ab} are dominated by λ, so they are absolutely continuous too. Let g_{ab} be
the density of λ_{ab} and D_{ab} that of μ_{ab}.

**2.2. Decomposition.** λ_{ab} = μ_{ab} + Σ_j κ_{j,ab}. Indeed the parts of the
large vertices with index > J have total mass at most
Σ_{J<j≤q_n} r_j²/(2n²) ≤ (r_{J+1}/2n)·Σ_{j≤q_n} r_j/n ≤ ½(r_{J+1}/n)(1 + q_n²/n),
whose limit is m_{J+1}/2 ≤ 1/(2J+2). Let n → ∞ and then J → ∞.

**2.3. D_{ab} = 1_{Ω∖K} g_{ab} a.e.** The measure κ_{j,ab} is supported on K_j.
So off K, 2.2 gives μ_{ab} = λ_{ab}. Now consider K_j. Its boundary is
Lebesgue-null by convexity, so μ_{ab}(∂K_j) = 0. If C is compact in int K_j, then
C ⊂ int Z_{(j)}ⁿ for large n (Hausdorff convergence of convex sets), and
μⁿ_{ab}(int Z_{(j)}ⁿ) = 0, because the tiles of small vertices have interiors
disjoint from Z_{(j)}ⁿ. So μ_{ab}(int C) = 0, hence μ_{ab}(K_j) = 0. Finally ∂Ẑ
is null. No mass is lost on boundaries or from shrinking polygons, by 2.1 and 2.2.

**2.4. Masses.** By the same tail bound Σ_{j≤q_n} r_j²/n² → S, and
Σ_{j≤q_n} r_j/n² → 0 by fact 3. So

Σ_{a≤b} μ_{ab}(Ẑ) = lim n^{−2} Σ_{v small} r_v(r_v−1)/2
 = lim (n(n−1) − Σ_{j≤q_n} r_j(r_j−1))/(2n²) = (1 − S)/2.  (2.1)

The pairs j < l in one class number at most ½Σ_a|A_a|² ≤ ½k(n/k+1)². So

Σ_a μ_{aa}(Ẑ) ≤ 1/(2k).  (2.2)

---

## 3. The local law

**Lemma 1.** For a < b, g_{ab}(x) = det(∇u_a(x), ∇u_b(x)) for a.e. x ∈ Ω.

*Proof.* Let φ ∈ C_c^∞(Ω) and let n be large. The functions u_aⁿ are Lipschitz
near supp φ. The integral of J(f,g) vanishes when f is Lipschitz with compact
support and g is Lipschitz, and J(φu_aⁿ,u_bⁿ) = φJ(u_aⁿ,u_bⁿ) + u_aⁿJ(φ,u_bⁿ). So
∫φ dλⁿ_{ab} = −∫ u_aⁿ J(φ,u_bⁿ). Here u_aⁿ → u_a strongly in L³ and
∇u_bⁿ ⇀ ∇u_b weakly in L^{3/2} on supp φ. In the limit,

∫ φ g_{ab} dx = −∫ u_a J(φ,u_b) dx for all φ ∈ C_c^∞(Ω).  (3.1)

Let x₀ be a Lebesgue point of g_{ab}, an L^{3/2}-Lebesgue point of ∇u_b, and a
point where fact 4 holds for u_a with p = 3/2, p* = 6. Almost every point
qualifies. Put A = ∇u_a(x₀), B = ∇u_b(x₀). Take φ ∈ C_c^∞(B_1) with ∫φ = 1 and use
φ((x−x₀)/ρ) in (3.1). Since ∫J(φ,u_b) = 0, we may replace u_a by u_a − u_a(x₀).
Divide by ρ² and substitute x = x₀ + ρy:

∫ φ(y) g_{ab}(x₀+ρy) dy = −∫ [(u_a(x₀+ρy) − u_a(x₀))/ρ] · det(∇φ(y), ∇u_b(x₀+ρy)) dy.

As ρ → 0 the bracket tends to A·y in L³(B_1) (as 6 ≥ 3), and ∇u_b(x₀+ρy) → B in
L^{3/2}(B_1). So g_{ab}(x₀) = −∫(A·y) det(∇φ,B) dy = ∫φ det(A,B) dy = det(A,B),
integrating by parts. ∎

By 2.3, for almost every x ∈ Ẑ there are planar vectors v_1,…,v_k (namely ∇u_a(x)
if x ∈ Ω∖K, and zero vectors if x ∈ K) with

D_{ab}(x) = |det(v_a, v_b)| for all a < b.  (3.2)

(Here g_{ab} ≥ 0, since λ_{ab} is a nonnegative measure.)

---

## 4. The local inequality

**Lemma 2.** Let r ≥ 2, |z_1| = … = |z_r| = 1 and P_m = Σ_j z_j^m. Then
Σ_{k=1}^{6} c_k|P_k|² ≥ a(6 − r).

With z_j = e^{2iθ_j}, Σ_{j,l} cos 2k(θ_j−θ_l) = |P_k|². So
Σ_{j≠l} F(θ_j−θ_l) = Σ c_k|P_k|² − r(1+a), and Lemma 2 is equivalent to

r + Σ_{j≠l} F(θ_j − θ_l) ≥ 2a(3 − r).  (4.1)

*Proof.* For r ≥ 6 the right side is ≤ 0 and c_k ≥ 0. Every P_k scales by a
unit factor when all z_j are multiplied by the same unit number, so we may
normalise z_1⋯z_r = 1. Let e_i be the elementary symmetric functions. Then
e_{r−i} = conj(e_i).

**r = 2.** Without normalising the product, take z = (1, e^{iφ}) and y = cos φ.
Then |P_k|² = 2 + 2T_k(y) with T_k the Chebyshev polynomial, and **[exact]**
Σc_k|P_k|² − 4a = (1+y)Q(y),

Q(y) = 3559/2000 + (12033/50000)y + (34209/62500)y² − (40509/62500)y³ − (20412/15625)y⁴ + (21672/15625)y⁵,

and Q > 0 on [−1,1] (positive Bernstein coefficients after one bisection; also a
Sturm count of zero roots). Equality holds only for y = −1.

**r = 3.** Let p = P_1 = e_1, so e_2 = p̄, e_3 = 1. If |p| ≥ 11/25, then
c_1|p|² ≥ 3a **[exact]** and we are done. Let |p| < 11/25, s = |p|² and
t = Re p³, so |t| ≤ s^{3/2}. From P_k = pP_{k−1} − p̄P_{k−2} + P_{k−3}
**[exact]**:

- |P_1|² = s, |P_2|² = s² + 4s − 4t,
- |P_4|² = s⁴ + 12s³ − 28s² + 16s + 8t² + t(16 − 8s − 8s²),
- |P_5|² = s⁵ + 15s⁴ − 15s³ − 25s² + 25s + t²(20s − 20) + t(−10s³ − 40s² + 100s − 50),
- |P_6|² = s⁶ + 18s⁵ + 9s⁴ − 158s³ + 198s² − 72s + 9 − 16t³ + t²(36s² − 36) + t(−12s⁴ − 84s³ + 216s² − 132s + 24).

(c_3 = 0, so P_3 is not needed.) Let E(s,t) = Σc_k|P_k|² − 3a. Its t³
coefficient is the constant −16c_6. Its t² coefficient C(s) is a quadratic in s
whose s and s² coefficients are positive. On our range therefore
∂²E/∂t² ≤ 2C((11/25)²) + 96c_6(11/25)³ = −1.27995809550336 < −1.27 **[exact]**.
So E is concave in t for |t| ≤ s^{3/2}, and it is at least the smaller of its values at t = ±s^{3/2}.
Those are the values of H(x) = E(x²,x³) at x = ±s^{1/2}, where **[exact]**

H(x) = Σ_k c_k(1 + 2T_k((x−1)/2))² − 3a.

(This is the case z = (1, e^{iφ}, e^{−iφ}), x = 1 + 2cos φ.) H is an explicit
rational polynomial of degree 12. It is positive on [−11/25, 11/25] **[exact]**
(positive Bernstein coefficients on three subintervals; also a Sturm count of
zero roots). The margin is small: the minimum of H is about 0.00035, near
x = −0.201.

**r = 4.** Let p = e_1, e_3 = p̄, e_4 = 1, q = e_2 real, ρ = |p|. Trivially |q| ≤ 6.
If ρ² ≥ 13/100, then c_1ρ² ≥ 2a **[exact]**. Let ρ² < 13/100. We have
P_2 = p² − 2q and P_4 = p⁴ − 4p²q + 2q² + 4ρ² − 4. From X² ≥ 8X − 16 with
X = −Re P_4 and c_4 = a/8,

c_4|P_4|² ≥ a(X − 2) = 2a − a(4ρ² + 2q² − 4q Re p² + Re p⁴).

With c_2|P_2|² = 0.531a(4q² − 4q Re p² + ρ⁴) this gives

Σc_k|P_k|² − 2a ≥ (c_1 − 4a)ρ² + 0.124a q² + 1.876a q Re p² + 0.531aρ⁴ − a Re p⁴
 ≥ ρ²[c_1 − 4a − 1.876a·6 − 0.469a·(13/100)] ≥ 0,

because the bracket is 0.99748 − 0.252 − 0.709128 − 0.00384111 = 0.03251089 > 0.0325
**[exact]**.

**r = 5.** Let p = e_1, e_4 = p̄, e_5 = 1, q = e_2, e_3 = q̄, ρ = |p|. If
ρ ≥ 13/50, then c_1ρ² ≥ a. If |P_2| ≥ 7/5, then c_2|P_2|² ≥ 0.531·1.96a ≥ a.
Otherwise, from P_2 = p² − 2q, |q| ≤ (7/5 + ρ²)/2 ≤ 3/4. Newton's identities give

P_5 = p⁵ − 5p³q + 5pq² + 5p²q̄ − 5|q|² − 5ρ² + 5.

From X² ≥ 10X − 25 with X = Re P_5 and c_5 = a/25,

c_5|P_5|² ≥ a − 2a|q|² − 2aρ² + 2a Re(pq² + p²q̄ − p³q) + (2/5)a Re p⁵.

Add c_1ρ² and c_2|P_2|² = 0.531a(4|q|² − 4Re(p²q̄) + ρ⁴):

Σc_k|P_k|² − a ≥ ρ²[c_1 − 2a − 0.124a|q| − 2aρ|q| − (2/5)aρ³] + 0.124a|q|² − 2aρ|q|²
 ≥ (4/5)ρ² − 2aρ|q|² + 0.124a|q|²,

as the bracket is at least 4/5 for ρ ≤ 13/50, |q| ≤ 3/4 **[exact]**. This
quadratic in ρ has discriminant 4a|q|²(a|q|² − 0.0992) ≤ 0, because
a|q|² ≤ 9a/16 < 0.0355. So it is ≥ 0. ∎

---

## 5. The determinant inequality

**Lemma 3.** For planar vectors v_1,…,v_k there are angles θ_1,…,θ_k with

Σ_{j,l} |det(v_j,v_l)| F(θ_j − θ_l) ≤ −β Σ_{j,l} |det(v_j,v_l)|.  (5.1)

*Proof.* If the v_j do not span the plane, all determinants vanish and both sides
are 0. Suppose they span. The function T ↦ Σ_j|Tv_j| on SL₂(ℝ) tends to infinity
with ‖T‖, so it has a minimum. Replace v_j by Tv_j at a minimum. This preserves
all determinants. For a symmetric traceless matrix A the derivative of
Σ_j|e^{sA}v_j| at s = 0 vanishes, that is, Σ_j |v_j|⟨e_j, Ae_j⟩ = 0 with
e_j = v_j/|v_j| (sum over v_j ≠ 0). Write e_j = (cos θ_j, sin θ_j). Taking
A = diag(1,−1) and A = the coordinate swap gives

Σ_j |v_j| e^{2iθ_j} = 0.  (5.2)

For v_j = 0 choose θ_j arbitrarily. Let G(u) = |sin u|(β + F(u)). Since
|det(v_j,v_l)| = |v_j||v_l||sin(θ_j−θ_l)|, (5.1) says
Σ_{j,l}|v_j||v_l| G(θ_j − θ_l) ≤ 0.

With s_m = 1/(1 − 4m²) we have |sin u| = (2/π)Σ_{m∈ℤ} s_m e^{2imu}. So
G(u) = (2/π)Σ_{m∈ℤ} g_m e^{2imu}, absolutely convergent, with

g_m = βs_m + ½Σ_k c_k(s_{m−k} + s_{m+k}).

- g_0 = β + Σ_k c_k/(1 − 4k²) = 0 by the choice of β.
- For |m| ≥ 7 every s occurring is negative, so g_m < 0.
- For 2 ≤ |m| ≤ 6, g_m < 0 **[exact]**. The values are about −0.18692, −0.05825,
  −0.02309, −0.01905, −0.000147 for m = 2,…,6.

Finally Σ_{j,l}|v_j||v_l| e^{2im(θ_j−θ_l)} = |Σ_j|v_j|e^{2imθ_j}|² ≥ 0, and it
vanishes for m = ±1 by (5.2). So the sum is ≤ 0. ∎

---

## 6. Proof of Theorem A

For each small vertex v choose a point p_v ∈ Z_v. Define measures on Ẑ, with sums
over small vertices,

ιⁿ = n^{−2}Σ r_v δ_{p_v},  σⁿ = n^{−2}Σ (3 − r_v)δ_{p_v},

and let μ̃ⁿ_{ab} put mass n^{−2} at p_v for each pair j < l through v with
j ∈ A_a, l ∈ A_b. Since r_v ≤ r_v(r_v−1) and |3 − r_v| ≤ r_v for r_v ≥ 2, all
masses are at most 1. Pass to a further subsequence with ιⁿ → ι, σⁿ → σ. Since the
polygons of small vertices shrink uniformly, μ̃ⁿ_{ab} has the same limit μ_{ab} as
μⁿ_{ab}.

Fix θ ∈ ℝ^k. Apply (4.1) at each small vertex, giving pseudoline j the angle
θ_{a(j)}. Each unordered pair counts twice, so

ιⁿ + 2Σ_{a≤b} F(θ_a − θ_b) μ̃ⁿ_{ab} − 2aσⁿ ≥ 0,

and in the limit

ι − 2aσ + 2Σ_{a≤b} F(θ_a − θ_b) μ_{ab} ≥ 0.  (6.1)

Let e(x) be the density of the absolutely continuous part of the finite signed
measure ι − 2aσ. Its singular part is ≥ 0 by (6.1), because the μ_{ab} are
absolutely continuous. Use (6.1) for a countable dense set of θ and the
continuity of F: for a.e. x and **all** θ ∈ ℝ^k simultaneously,

e(x) + 2Σ_{a<b} F(θ_a − θ_b)D_{ab}(x) + 2(1+a)Σ_a D_{aa}(x) ≥ 0.

Fix such an x at which (3.2) also holds, and choose θ from Lemma 3 for the vectors
in (3.2). As the diagonal determinants vanish, (5.1) reads
2Σ_{a<b}F(θ_a−θ_b)D_{ab}(x) ≤ −2βΣ_{a<b}D_{ab}(x). So

e(x) ≥ 2βΣ_{a<b}D_{ab}(x) − 2(1+a)Σ_a D_{aa}(x) for a.e. x.

The angles no longer appear, so no measurable choice of them is needed.
Integrate, and use (2.1) and (2.2):

ι(Ẑ) − 2aσ(Ẑ) ≥ β(1 − S) − (β + 1 + a)/k.  (6.2)

Here ι(Ẑ) ≤ lim I/n² = L. Since the arrangements are not pencils, fact 2 gives

Σ_{v small}(3 − r_v) ≥ 3 − Σ_{v large}(3 − r_v) ≥ 3 − 3q_n,

so σ(Ẑ) ≥ lim(3 − 3q_n)/n² = 0. Hence L ≥ β(1−S) − (β+1+a)/k. The left side and S
do not depend on k. Let k → ∞ and use β = c: L ≥ c(1 − S). ∎

---

## 7. The finite statements

**(a)** Fix ε ∈ (0,1). A pencil with n ≥ 2 pseudolines has exactly one vertex, with
r_v = n ≥ εn, so the right side of (a) is −εn² < 0 < I. (A single pseudoline is a
pencil without a vertex. There I = 0 and the right side is c − ε, so the inequality
fails at n = 1 when ε < c. This does not matter, since (a) concerns only large n.)
Suppose no N(ε) exists for this ε. Then the inequality fails for arrangements with
n ≥ 2 and n → ∞, and none of them is a pencil. So there are arrangements, not
pencils, with n → ∞ and I < c(n² − Σ_{r_v≥εn} r_v²) − εn². Pass to a subsequence
with r_j/n → m_j for all j and I/n² → L (I ≤ n²). Let
B = lim n^{−2}Σ_{r_v≥εn} r_v², after a further subsequence. Every j with m_j > ε is
counted for large n, so

B ≥ Σ_{m_j>ε} m_j² = S − Σ_{m_j≤ε} m_j² ≥ S − εΣ_j m_j ≥ S − ε.

So L ≤ c(1 − B) − ε ≤ c(1 − S) + cε − ε < c(1 − S), as c < 1. This contradicts
Theorem A. So some N(ε) exists.

**(b)** Suppose there are arrangements with n → ∞, all r_v ≤ n/200, and
I ≤ (1/3 + 1/100000)n². We may take n ≥ 2. They are not pencils, since a pencil with
n ≥ 2 has a vertex with r_v = n > n/200. Pass to a subsequence as above. Then
m_j ≤ 1/200, so S ≤ (1/200)Σ_j m_j ≤ 1/200, and Theorem A gives

L ≥ c·199/200 > 1/3 + 1.7/100000 **[exact]**,

while L ≤ 1/3 + 1/100000, a contradiction. So for some N₀, which we may take to be
at least 200000, every such arrangement with n ≥ N₀ has I > (1/3 + 1/100000)n².
Some pseudoline then has at least I/n > n/3 + n/100000 ≥ n/3 + 2 > ⌈n/3⌉ + 1
vertices. The last sentence of (b) is the contrapositive of this. ∎

---

## 8. What the finite tests cover

`verify.py` repeats every computation marked **[exact]** in rational arithmetic and
tests the comparisons printed there. In Lemma 2 it finds that the curvature bound for
r = 3 equals −1.27995809550336 and tests that this is below −1.27, finds that the
bracket for r = 4 equals 0.03251089 and tests that this is above 0.0325, and compares
the printed formulas for |P_1|², |P_2|², |P_4|², |P_5|², |P_6|² with the recursion. In
Lemma 3 it tests the signs of g_2,…,g_6 and their printed roundings. It also runs
bounded tests, which are not part of the proof: inequality (4.1) on grids of angles and by
random descent for r = 2,…,5; Lemma 3 on 1480 random and nearly degenerate sets of 2
to 12 vectors; the tiling, area and Jacobian identities of Section 1, in rational
arithmetic, on 400 random wiring diagrams with 3 to 12 pseudolines, about a third of
them started with a vertex on ⌊n/2⌋ of the pseudolines; and the m side lines of a regular m-gon with its m
symmetry axes, for m = 5, 6, 9, 12, 20. In this family n = 2m. For every m ≥ 3 the
vertices are the centre, of multiplicity m, then m(m−1)/2 vertices of multiplicity 3,
each on two sides and one axis, and m vertices of multiplicity 2, each on one side and
the axis perpendicular to it. Indeed the axes meet only in the centre, no three sides
are concurrent (they touch one circle), and the common point of two sides, at infinity
if they are parallel, lies on the axis that exchanges them. For a fixed side the m−1
other sides give m−1 different axes in this way, and the remaining axis is
perpendicular to it. So for m ≥ 4 the centre is the only vertex of
multiplicity m, while for m = 3 the centre and the three corners of the triangle all
have multiplicity 3. Hence I = m + 3m(m−1)/2 + 2m = 3m(m+1)/2 and
I/n² = 3(m+1)/(8m) → 3/8, against c·3/4 ≈ 0.2513 on the right side of Theorem A.
