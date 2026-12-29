# Target statement

## Setting

A **pseudoline** is a simple closed curve in the real projective plane whose
complement is connected. An **arrangement of n pseudolines**, where n ≥ 1, is
a set of n distinct pseudolines, any two of which meet in exactly one point and
cross there. Straight lines are a special case, and nothing here assumes that the
curves can be straightened. A **vertex** is a point lying on at least two of
the pseudolines. For a vertex v, its **multiplicity** r_v is the number of
pseudolines of the arrangement through v. Put

  I = Σ_v r_v  (sum over all vertices).

I counts incidences between vertices and pseudolines. Equivalently, I is the
sum over the pseudolines of the number of distinct vertices on each, so some
pseudoline has at least I/n vertices. Every pair of pseudolines meets at
exactly one vertex, so Σ_v r_v(r_v − 1) = n(n − 1). The symbol ⌈x⌉ denotes
the least integer at least x.

The motivating open question asks whether every arrangement of n ≥ 3
pseudolines that do not all pass through one point contains a pseudoline with
at least ⌈n/3⌉+1 vertices. The statement below does not settle that question.

## Claim

Let c = 89828723/268125000 (about 0.33503).

**(a)** For every ε in (0,1) there is an integer N(ε) such that every
arrangement of n ≥ N(ε) pseudolines satisfies

  I ≥ c·(n² − Σ r_v²) − ε·n²,

where the sum runs only over the vertices v with r_v ≥ ε·n.

**(b)** There is an integer N₀ such that every arrangement of n ≥ N₀
pseudolines in which every vertex satisfies r_v ≤ n/200 has

  I > (1/3 + 1/100000)·n²,

and therefore contains a pseudoline with at least ⌈n/3⌉+1 vertices.
Equivalently, for n ≥ N₀, an arrangement in which every pseudoline has at most
⌈n/3⌉ vertices must have a vertex lying on more than n/200 of its pseudolines.

## Quantifiers

N(ε) depends only on ε. N₀ is an absolute constant. No explicit value is
claimed for either. Arrangements with all pseudolines through one point are
included in (a); for n ≥ 2 they cannot satisfy the hypothesis of (b).
