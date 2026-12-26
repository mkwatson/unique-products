#!/usr/bin/env python3
"""
Independent SnapPy verification of:
1. Weeks manifold m003(-3,1) and m003(-4,3): presentations, volumes, homology,
   high-precision geometric holonomy in SL_2(C), trace field / invariant trace field,
   and exact match with our algebraic trace characters (x, y, z) over F(theta) = 0.
2. Independent recomputation of witness distinctness and product multiplicities
   directly from SnapPy's own high-precision holonomy matrices.
3. Geometric diagnostics (systole, short geodesics, Galois embeddings) for digestion.
"""
import json
from pathlib import Path
from collections import Counter
import mpmath as mp
import snappy

mp.mp.dps = 120  # 120 decimal digits (~400 bits)

def to_mp_mat(M):
    """Convert a SnapPy 2x2 matrix to mpmath 2x2 complex matrix."""
    return [
        [mp.mpc(str(M[0, 0].real()), str(M[0, 0].imag())),
         mp.mpc(str(M[0, 1].real()), str(M[0, 1].imag()))],
        [mp.mpc(str(M[1, 0].real()), str(M[1, 0].imag())),
         mp.mpc(str(M[1, 1].real()), str(M[1, 1].imag()))],
    ]

def mm(A, B):
    return [
        [A[0][0]*B[0][0] + A[0][1]*B[1][0], A[0][0]*B[0][1] + A[0][1]*B[1][1]],
        [A[1][0]*B[0][0] + A[1][1]*B[1][0], A[1][0]*B[0][1] + A[1][1]*B[1][1]],
    ]

def minv(A):
    return [[A[1][1], -A[0][1]], [-A[1][0], A[0][0]]]

def mneg(A):
    return [[-A[0][0], -A[0][1]], [-A[1][0], -A[1][1]]]

def mdet(A):
    return A[0][0]*A[1][1] - A[0][1]*A[1][0]

def mtr(A):
    return A[0][0] + A[1][1]

def mdist(A, B):
    return mp.sqrt(sum(abs(A[i][j] - B[i][j])**2 for i in range(2) for j in range(2)))

def eval_word(w, A, B):
    I = [[mp.mpc(1), mp.mpc(0)], [mp.mpc(0), mp.mpc(1)]]
    if w == '.':
        return I
    Ai, Bi = minv(A), minv(B)
    gs = {'a': A, 'A': Ai, 'b': B, 'B': Bi}
    cur = I
    for ch in w:
        cur = mm(cur, gs[ch])
    return cur

def eval_poly(coeffs, x):
    acc = mp.mpc(0)
    for c in reversed(coeffs):
        acc = acc * x + c
    return acc

def cluster_mats(mats, tol=mp.mpf('1e-60')):
    """Greedy exact clustering by Frobenius distance; verify massive gap."""
    reps = []
    counts = []
    max_intra = mp.mpf(0)
    for M in mats:
        found = False
        for idx, R in enumerate(reps):
            d = mdist(M, R)
            if d < tol:
                if d > max_intra:
                    max_intra = d
                counts[idx] += 1
                found = True
                break
        if not found:
            reps.append(M)
            counts.append(1)
    min_inter = mp.inf
    for i in range(len(reps)):
        for j in range(i + 1, len(reps)):
            d = mdist(reps[i], reps[j])
            if d < min_inter:
                min_inter = d
    return reps, counts, max_intra, min_inter

def check_manifold(name, expected_rels, F_coeffs, x_poly, y_poly, z_poly, A_words, B_words):
    print("=" * 78)
    print(f"MANIFOLD: {name}")
    M = snappy.Manifold(name)
    print(f"  volume       = {M.volume()}")
    print(f"  homology     = {M.homology()}")
    print(f"  solution     = {M.solution_type()}")
    print(f"  identify     = {M.identify()}")
    G = M.fundamental_group()
    gens = G.generators()
    rels = G.relators()
    print(f"  SnapPy gens  = {gens}")
    print(f"  SnapPy rels  = {rels}")
    assert gens == ['a', 'b'], f"Unexpected gens: {gens}"
    assert rels == expected_rels, f"Relators mismatch: {rels} vs {expected_rels}"
    print("  [PASS] SnapPy default presentation matches verbatim!")

    # Compute high-precision holonomy
    # Make sure we use the exact same presentation (default fundamental_group args)
    rho = M.polished_holonomy(bits_prec=400, fundamental_group_args=[])
    assert rho.generators() == ['a', 'b']
    assert rho.relators() == expected_rels
    A0 = to_mp_mat(rho.SL2C('a'))
    B0 = to_mp_mat(rho.SL2C('b'))
    print(f"  |det(A)-1|   = {float(abs(mdet(A0)-1)):.3e}")
    print(f"  |det(B)-1|   = {float(abs(mdet(B0)-1)):.3e}")

    # Find SL_2(C) sign lift (s_a, s_b) in {+1,-1}^2 so both relators equal +I
    I = [[mp.mpc(1), mp.mpc(0)], [mp.mpc(0), mp.mpc(1)]]
    good_lifts = []
    for sa in (1, -1):
        for sb in (1, -1):
            A = A0 if sa == 1 else mneg(A0)
            B = B0 if sb == 1 else mneg(B0)
            err1 = mdist(eval_word(expected_rels[0], A, B), I)
            err2 = mdist(eval_word(expected_rels[1], A, B), I)
            if err1 < mp.mpf('1e-80') and err2 < mp.mpf('1e-80'):
                good_lifts.append((sa, sb, A, B, err1, err2))
    print(f"  SL_2(C) lifts satisfying both relators = +I: {[(sa, sb) for sa, sb, *_ in good_lifts]}")
    assert len(good_lifts) >= 1

    # Check which lift matches our character (F(theta)=0, x, y, z)
    matched = None
    for sa, sb, A, B, err1, err2 in good_lifts:
        x = mtr(A)
        y = mtr(B)
        z = mtr(mm(A, B))
        # Here x_poly = [0, 1] so theta = x (or -x?)
        f_val = abs(eval_poly(F_coeffs, x))
        y_err = abs(y - eval_poly(y_poly, x))
        z_err = abs(z - eval_poly(z_poly, x))
        print(f"  Lift ({sa:+d},{sb:+d}): tr(a)={mp.nstr(x, 20)}")
        print(f"    |F(tr(a))| = {float(f_val):.3e}, |tr(b)-P_y| = {float(y_err):.3e}, |tr(ab)-P_z| = {float(z_err):.3e}")
        print(f"    relator errors: {float(err1):.3e}, {float(err2):.3e}")
        if f_val < mp.mpf('1e-80') and y_err < mp.mpf('1e-80') and z_err < mp.mpf('1e-80'):
            matched = (sa, sb, A, B, x, y, z)
    assert matched is not None, "No lift matched our character!"
    sa, sb, A, B, x, y, z = matched
    print(f"  [PASS] Geometric SL_2(C) holonomy matches exact character (F, x, y, z) to <1e-80!")

    # Trace field and invariant trace field via SnapPy
    try:
        tf = M.trace_field_gens().find_field(prec=300, degree=8, optimize=True)
        print(f"  SnapPy trace_field          = {tf}")
    except Exception as e:
        print(f"  SnapPy trace_field err      = {e}")
    try:
        itf = M.invariant_trace_field_gens().find_field(prec=300, degree=8, optimize=True)
        print(f"  SnapPy invariant_trace_fld  = {itf}")
    except Exception as e:
        print(f"  SnapPy inv_trace_field err  = {e}")

    # Short geodesics / systole
    try:
        ls = M.length_spectrum(1.5, grouped=True)
        print(f"  Shortest geodesics (<=1.5)  : {[(float(g.length.real), float(g.length.imag), g.multiplicity) for g in ls[:5]]}")
    except Exception as e:
        print(f"  length_spectrum err         = {e}")

    # Independent high-precision check of witness sets A and B
    Amats = [eval_word(w, A, B) for w in A_words]
    Bmats = [eval_word(w, A, B) for w in B_words]
    _, Ac, A_intra, A_inter = cluster_mats(Amats)
    _, Bc, B_intra, B_inter = cluster_mats(Bmats)
    print(f"  Witness |A|={len(A_words)} -> {len(Ac)} distinct (min sep = {float(A_inter):.3e})")
    print(f"  Witness |B|={len(B_words)} -> {len(Bc)} distinct (min sep = {float(B_inter):.3e})")
    assert len(Ac) == len(A_words) and len(Bc) == len(B_words)
    # Also check PSL_2(C) distinctness (no a1 = -a2!)
    min_psl_A = min(min(mdist(Amats[i], Amats[j]), mdist(Amats[i], mneg(Amats[j])))
                    for i in range(len(Amats)) for j in range(i+1, len(Amats)))
    min_psl_B = min(min(mdist(Bmats[i], Bmats[j]), mdist(Bmats[i], mneg(Bmats[j])))
                    for i in range(len(Bmats)) for j in range(i+1, len(Bmats)))
    print(f"  PSL_2(C) min separation: A={float(min_psl_A):.3e}, B={float(min_psl_B):.3e}")

    prods = [mm(a, b) for a in Amats for b in Bmats]
    reps, counts, P_intra, P_inter = cluster_mats(prods)
    hist = dict(sorted(Counter(counts).items()))
    print(f"  Products |AB|={len(reps)}, min_mult={min(counts)}, hist={hist}")
    print(f"  Clustering gap: max_intra={float(P_intra):.3e} vs min_inter={float(P_inter):.3e}")
    assert min(counts) >= 2
    assert P_intra < mp.mpf('1e-80') and P_inter > mp.mpf('1e-5')
    print("  [PASS] Independent high-precision SnapPy matrix check matches exact CH-algebra!")
    return hist

if __name__ == '__main__':
    with open(Path(__file__).resolve().parent / 'witness_pairs.json') as f:
        data = json.load(f)
    h0 = check_manifold(
        'm003(-3,1)',
        ['aabbaaBaB', 'aabbAbAbb'],
        [-1, -1, 0, 1],
        [0, 1], [0, 1], [0, -1, 1],
        data['weeks']['A'], data['weeks']['B']
    )
    assert h0 == {2: 404, 3: 89, 4: 34, 5: 14, 6: 4, 7: 1, 8: 1}
    h3 = check_manifold(
        'm003(-4,3)',
        ['ababAbbAb', 'aabAbaabAbaabAbaaB'],
        [-1, 1, -1, -1, 1],
        [0, 1], [1, 2, 0, -1], [-1, 1, 1, -1],
        data['m003_4_3']['A'], data['m003_4_3']['B']
    )
    assert h3 == {2: 100, 3: 33, 4: 4}
    print("\nALL SNAPPY INDEPENDENT CHECKS PASSED!")
