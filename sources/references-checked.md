# Places for the three attributed results in §0

| Work consulted | Cited place | Use |
| --- | --- | --- |
| Stefan Felsner and Jacob E. Goodman, [Pseudoline arrangements](https://www.csun.edu/~ctoth/Handbook/chap5.pdf) | Chapter 5, Theorem 5.1.4, p. 127 | Wiring representation, attributed to Jacob E. Goodman. The original paper was available only at abstract level. Lean constructs the incidence data it needs. |
| Piotr Pokora, [Hirzebruch-type inequalities viewed as tools in combinatorics](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v28i1p9/pdf) | Theorem 3, journal version, p. 2 | Eberhard Melchior’s inequality for nonconcurrent real lines. The original article was not read. The written argument derives the pseudoline version. Lean uses the descent estimate. |
| Lawrence Craig Evans and Ronald F. Gariepy, [Measure Theory and Fine Properties of Functions](https://doi.org/10.1201/b18333) | Revised edition, §6.1.2, Theorem 6.2, p. 260 | Sobolev differentiability in the integral norm used in §3. The attribution to Alberto P. Calderón and Antoni Zygmund follows §0 of the written proof. Their original article was not read. Lean uses Lipschitz differentiability. |

In §0, fact 4 specializes Theorem 6.2 to dimension two. Section 3 uses
it with p = 3/2, so the Sobolev exponent 2p/(2 − p) is 6.

```json
{
  "standard": "cited-places v1",
  "places": [
    {
      "key": "evans",
      "place": "Theorem 6.2",
      "opened": "https://doi.org/10.1201/b18333",
      "edition": "Revised edition (2015), §6.1.2, p. 260",
      "words": "THEOREM 6.2 (Differentiability for Sobolev functions)."
    }
  ]
}
```
