"""Expand the two integral elements of a Dietzel row. Python 3, no packages.
Run without arguments for all eight support counts, or pass a row (1 to 8)
to emit one TSV with both coefficient columns. Permutation images start at 1.
"""
import re
import sys
from pathlib import Path

I = tuple(range(8))
identity = I, (0,) * 8


def compose(p, q):
    return tuple(p[j] for j in q)


def inverse(p):
    return tuple(p.index(j) for j in I)


def mul(g, h):
    p, v = g
    q, u = h
    w = list(v)
    for j in I:
        w[p[j]] += u[j]
    return compose(p, q), tuple(w)


def inv(g):
    p, v = g
    return inverse(p), tuple(-v[p[j]] for j in I)


def rows():
    data = (Path(__file__).parent / 'Order/Units/Eight.lean').read_text()
    table = {k: tuple(map(int, v.split())) for k, v in
             re.findall(r'def (p\d_\d) := perm \(eight ([\d ]+)\)', data)}
    for ps, i, j in re.findall(r'def case\d : Row := ⟨\(eight ([^)]*)\), (\d), (\d)⟩', data):
        s = [table[p] for p in ps.split()]
        for a in I:
            for b in I:
                k = s[a][b]
                l = inverse(s[k])[a]
                assert compose(s[a], s[b]) == compose(s[k], s[l])
        yield s, int(i), int(j)


class ZG(dict):
    def __add__(self, other):
        r = self.copy()
        for g, v in other.items():
            r[g] = r.get(g, 0) + v
        return ZG((g, v) for g, v in r.items() if v)

    def __neg__(self):
        return ZG((g, -v) for g, v in self.items())

    def __sub__(self, other):
        return self + (-other)

    def __mul__(self, other):
        r = {}
        for g, v in self.items():
            for h, w in other.items():
                z = mul(g, h)
                r[z] = r.get(z, 0) + v * w
        return ZG((g, v) for g, v in r.items() if v)

    def __pow__(self, n):
        if n < 0:
            (g,) = self
            assert self[g] == 1
            return ZG({inv(g): 1}) ** (-n)
        v = e
        for _ in range(n):
            v = v * self
        return v


e = ZG({identity: 1})


def geom(g, n):
    return sum((g**i for i in range(n)), ZG())


def unit(s, i, j):
    x = [ZG({(s[k], tuple(int(l == k) for l in I)): 1}) for k in I]
    a, c = x[0] * x[i]**-1, x[0] * x[j]**-1
    b, y, z = a**2, a**4, c**2
    v = y**-1
    theta = y + v
    k = e - y + (e + y*c) * geom(a, 4) * a * (e + c)
    l = e - v + (e - c) * v * geom(a*z, 4) * a * (e - y*c)
    assert k*l == l*k == e + e - theta
    S = theta**2 + theta - (e + e + e)
    H = (e + v**9) * (y - e) * y**4
    t = y**9
    Q = k * (b + b**-1) * l
    X, Y = S + Q, S - Q
    gy, gv = next(iter(y)), next(iter(v))
    odd = ZG((g, r) for g, r in X.items() if mul(g, gy) == mul(gv, g))
    assert (X - odd)*y == y*(X - odd)
    N = v**4 * geom(y, 9)
    assert X*Y == Y*X == N
    assert H*N == t - t**-1
    # Compute DX as X_odd H (YX), avoiding the full product of the two units.
    assert odd * H * N == X*t - t*X == t**-1 * X - X * t**-1
    D = odd * H * Y
    U, V = t + D, t**-1 - D
    assert U + V == t + t**-1
    assert all(sum(abs(r) == 1 for r in W.values()) > 1 for W in (U, V))
    return U, V


if __name__ == '__main__':
    cases = list(rows())
    assert len(cases) == 8
    pick = int(sys.argv[1]) if len(sys.argv) == 2 else None
    if pick is not None and not 1 <= pick <= 8:
        sys.exit("expected row 1 to 8")
    if pick is None:
        print("row i j |U| |V| abs1(U) abs1(V) maxabs")
    for n, (s, i, j) in enumerate(cases, 1):
        if pick and n != pick:
            continue
        U, V = unit(s, i, j)
        if pick:
            print("images\ttranslation\tU\tV")
            for g in sorted(U.keys() | V.keys()):
                p, u = g
                print(''.join(str(i+1) for i in p), ','.join(map(str, u)),
                      U.get(g, 0), V.get(g, 0), sep='\t')
        else:
            print(n, i+1, j+1, len(U), len(V),
                  *(sum(abs(r) == 1 for r in W.values()) for W in (U, V)),
                  max(abs(r) for W in (U, V) for r in W.values()))
