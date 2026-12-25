"""Expand the binary units in the companion and check both products.
Pass 8 or 24 to print the two supports in that dimension, one term per line.
The first column identifies the factor. The remaining columns give the point
label, then the scaled displacement. Indices of coordinates start at zero.
"""
import sys
from itertools import product


def fifth(i, j):
    # Rotation exponent and displacement modulo 1 - zeta.
    return [((i + k * j) % 5, j) for k in range(5)] + [(j, i)]


def lift5(i, j):
    return (i, j), tuple(t for _, v in fifth(i, j) for t in (v, 0, 0, 0))


def mul5(g, h):
    (i, j), v = g
    (k, l), w = h
    out = []
    for block, (r, _) in enumerate(fifth(i, j)):
        start = 4 * block
        u = w[start:start + 4] + (0,)
        u = u[5-r:] + u[:5-r]
        out.extend(v[start+t] + u[t] - u[4] for t in range(4))
    return ((i + k) % 5, (j + l) % 5), tuple(out)


def pack(v):
    # Differences of two sums have digits of absolute value less than 4096.
    assert max(map(abs, v)) < 1024
    return sum(x << (12 * i) for i, x in enumerate(v))


def check5(u, v):
    # Compute a single residue class at a time.
    def buckets(support):
        parts = {}
        for p, w in support:
            for i, (_, t) in enumerate(fifth(*p)):
                assert sum(w[4*i:4*i+4]) % 5 == t
            parts.setdefault(p, []).append(w)
        return parts

    left, right = buckets(u), buckets(v)
    for i, j in product(range(5), repeat=2):
        parity = set()
        for p, vectors in left.items():
            q = ((i - p[0]) % 5, (j - p[1]) % 5)
            rotated = [pack(mul5((p, (0,) * 24), (q, w))[1]) for w in right.get(q, [])]
            for x in map(pack, vectors):
                parity.symmetric_difference_update(x + y for y in rotated)
        assert parity == ({0} if i == j == 0 else set())


def rotate(a, b, n):
    for _ in range(n):
        a, b = -b, a - b
    return a, b


def lift8(signs, i, j, k):
    roots = [(1, 0), (0, 1), (-1, -1)]
    a, b = (0, 0) if signs == (1, 1, 1) else roots[signs.index(1)]
    return (signs, i, j, k), (3*k, 3*k, 3*k, 3*a, 3*b, 4*i, 2*i, 2*j)


def mul8(g, h):
    (s, i, j, k), v = g
    (t, m, n, l), w = h
    signs = tuple(s[r] * t[(r-i) % 3] for r in range(3))
    point = signs, (i + m) % 3, (j + (-1)**k * n) % 3, k ^ l
    a, b = w[5:7]
    image = [s[r] * w[(r-i) % 3] for r in range(3)]
    image.extend(rotate(w[3], w[4], i))
    image.extend(rotate(b - a if k else a, b, j))
    image.append((-1)**k * w[7])
    return point, tuple(x + y for x, y in zip(v, image))


def pair(multiply, identity, a, b, m, n):
    one = {identity}

    def mul(*factors):
        out = one
        for factor in factors:
            terms = set()
            for x, y in product(out, factor):
                terms.symmetric_difference_update([multiply(x, y)])
            out = terms
        return out

    def power(x, degree):
        return mul(*([x] * degree))

    def series(x, length):
        terms = set()
        for i in range(length):
            terms ^= power(x, i)
        return terms

    def side(x, degree, y, z):
        w = mul(z, z, x)
        assert power(w, degree) == y
        k = mul(x, series(x, degree))
        inv = mul(x, series(w, degree))
        return k, inv, (one ^ y) ^ mul(one ^ z, k, one ^ z), (one ^ y) ^ mul(one ^ z, inv, one ^ z)

    y, z = power({a}, m), power({b}, n)
    assert y != one and z != one and mul(y, z) == mul(z, y)
    k, i, alpha, alpha1 = side({a}, m, y, z)
    l, j, beta, beta1 = side({b}, n, z, y)
    u = one ^ mul(one ^ z, k, j, one ^ y) ^ mul(alpha, l, i, beta1)
    v = one ^ mul(one ^ y, l, i, one ^ z) ^ mul(beta, k, j, alpha1)
    if multiply is mul5:
        check5(u, v)
        check5(v, u)
    else:
        assert mul(u, v) == mul(v, u) == one
    return u, v


def example(dim):
    if dim == 24:
        return pair(mul5, lift5(0, 0), lift5(1, 0), lift5(0, 1), 5, 5)
    signs = [(x, y, x*y) for x, y in product((-1, 1), repeat=2)]
    lifts = [lift8(*p) for p in product(signs, range(3), range(3), range(2))]
    for g, h in product(lifts, repeat=2):
        p, v = mul8(g, h)
        assert all((x - y) % 6 == 0 for x, y in zip(v, lift8(*p)[1]))
    e = (1, 1, 1)
    return pair(mul8, lift8(e, 0, 0, 0), lift8(e, 1, 1, 0), lift8((-1, -1, 1), 1, 0, 1), 3, 2)


if __name__ == '__main__':
    if not __debug__ or sys.argv[1:] not in ([], ['8'], ['24']):
        sys.exit('Run python3 -B binary.py [8|24] with assertions enabled.')
    for d in ([int(sys.argv[1])] if sys.argv[1:] else [8, 24]):
        u, v = example(d)
        assert len(u) == len(v) == {8: 217, 24: 7813}[d]
        if len(sys.argv) == 1:
            print(f'Dimension {d}, {len(u)} and {len(v)} terms, UV = VU = 1')
        else:
            for name, support in [('U', u), ('V', v)]:
                for p, w in sorted(support):
                    label = (*p[0], *p[1:]) if d == 8 else p
                    print(name, *label, *w, sep='\t')
