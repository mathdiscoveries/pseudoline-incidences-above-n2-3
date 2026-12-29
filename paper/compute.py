"""Exact certificates for the trigonometric polynomial in the paper."""

# Standard Library
from fractions import Fraction as Q
from math import comb

A = Q(63, 1000)
H = Q(43, 125)
C = (1 - A / 25, (Q(7, 8) - H) * A, 0, A / 8, A / 25, H * A)
B = sum(c / Q(4 * k * k - 1) for k, c in enumerate(C, 1))


def fourier(m):
    def coeff(j):
        return Q(1, 1 - 4 * j * j)
    return B * coeff(m) + sum(
        c * (coeff(m - k) + coeff(m + k)) / 2 for k, c in enumerate(C, 1))


def values(x, triple):
    y = (x - 1) / 2 if triple else x
    prev, cur = Q(1), y
    result = -(3 if triple else 4) * A
    for c in C:
        result += c * ((1 + 2 * cur)**2 if triple else 2 + 2 * cur)
        prev, cur = cur, 2 * y * cur - prev
    return result if triple else result / (1 + x)


def bernstein(left, right, triple):
    """Interpolate a degree d polynomial at (j+1)/(d+2), in (0,1)."""
    d = 12 if triple else 5
    rows = []
    for j in range(d + 1):
        u = Q(j + 1, d + 2)
        x = left + (right - left) * u
        row = [comb(d, i) * u**i * (1 - u)**(d - i) for i in range(d + 1)]
        rows.append(row + [values(x, triple)])
    for j in range(d + 1):
        rows[j] = [v / rows[j][j] for v in rows[j]]
        for i in range(d + 1):
            if i != j:
                rows[i] = [x - rows[i][j] * y
                           for x, y in zip(rows[i], rows[j])]
    return [row[-1] for row in rows]


def margins():
    for triple, radius, n in [(False, Q(1), 2), (True, Q(11, 25), 4)]:
        for i in range(n):
            lo = radius * (2 * i - n) / n
            yield min(bernstein(lo, lo + 2 * radius / n, triple))


def main():
    # First Party
    from ouropen_emit import Emitter

    out = Emitter()
    out.check('coefficient', B == Q(89828723, 268125000) and sum(C) == 1 + A)
    out.check('cap', B * Q(199, 200) > Q(1, 3) + Q(17, 1000000))
    out.check('fourier', fourier(0) == 0 and
              max(fourier(m) for m in range(2, 7)) < -Q(1, 10000))
    lower = (409, 17790, 5, 1, 33, 62)
    for index, (value, bound) in enumerate(zip(margins(), lower, strict=True)):
        out.check(f'bernstein_{index}', 10000 * value > bound)
    x = Q(11, 25)
    curvature = 8 * C[3] + 20 * C[4] * (x*x - 1) + 36 * C[5] * (x**4 - 1)
    out.check('concavity', 2 * curvature + 96 * C[5] * x**3 < -1)
    out.save()


if __name__ == '__main__':
    main()
