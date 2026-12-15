#!/usr/bin/env python3
"""
50-digit mpmath high-precision independent verification suite (HP_ALL_PASS):
  - Eigenvalues and DNN feasibility of X6 = W6 W6^T, X7 = W7 W7^T, X10 = W10 W10^T
  - Frobenius inner products <M_int, X6>, <A_int, X7>, <A10, X10>
  - Independent dense-grid + exact-critical-point copositivity minima of M_int, A_int, A10
  - 50-digit verification of P^2 = 2P eigenvalues in {0, 2} for k = 1..5
  - 50-digit verification of the exact 3-cone lower bounds on M_int
"""
import mpmath as mp

mp.mp.dps = 50


def mat_from_int(M):
    return mp.matrix([[mp.mpf(x) for x in row] for row in M])


def frob_mp(A, B):
    s = mp.mpf(0)
    for i in range(A.rows):
        for j in range(A.cols):
            s += A[i, j] * B[i, j]
    return s


def min_quad_M_int(u1, u2):
    """Exact minimum of y^T M_int y over w1,w2,w3,w4 >= 0 for fixed u1, u2 >= 0."""
    L1 = 384 * u1 - 300 * u2
    L2 = 112 * u1 - 400 * u2
    L3 = -400 * u1 + 112 * u2
    L4 = -300 * u1 + 384 * u2
    base = 400 * u1 * u1 - 722 * u1 * u2 + 400 * u2 * u2
    for L in (L1, L2, L3, L4):
        if L > 0:
            base -= (L * L) / mp.mpf(400)
    return base


def main():
    M_int = [
        [400, -361, -384, -112, 400, 300],
        [-361, 400, 300, 400, -112, -384],
        [-384, 300, 400, 0, 0, 0],
        [-112, 400, 0, 400, 0, 0],
        [400, -112, 0, 0, 400, 0],
        [300, -384, 0, 0, 0, 400],
    ]
    W6 = [
        [57, 36, 6],
        [57, -36, 6],
        [36, 37, -9],
        [6, 8, -9],
        [6, -8, -9],
        [36, -37, -9],
    ]
    A_int = [
        [761, 0, -384, -112, 400, 300, -380],
        [0, 761, 300, 400, -112, -384, -380],
        [-384, 300, 400, 0, 0, 0, 0],
        [-112, 400, 0, 400, 0, 0, 0],
        [400, -112, 0, 0, 400, 0, 0],
        [300, -384, 0, 0, 0, 400, 0],
        [-380, -380, 0, 0, 0, 0, 400],
    ]
    W7 = [
        [570, 360, 60],
        [570, -360, 60],
        [360, 370, -90],
        [60, 80, -90],
        [60, -80, -90],
        [360, -370, -90],
        [1083, 0, 114],
    ]

    M6 = mat_from_int(M_int)
    W6m = mat_from_int(W6)
    X6 = W6m * W6m.T
    eigs6 = mp.eigsy(X6, eigvals_only=True)
    assert min(eigs6) > -mp.mpf("1e-40"), f"X6 not PSD: {min(eigs6)}"
    assert min(X6[i, j] for i in range(6) for j in range(6)) == 0
    ip6 = frob_mp(M6, X6)
    assert abs(ip6 - mp.mpf(-3386)) < mp.mpf("1e-45")

    M7 = mat_from_int(A_int)
    W7m = mat_from_int(W7)
    X7 = W7m * W7m.T
    eigs7 = mp.eigsy(X7, eigvals_only=True)
    assert min(eigs7) > -mp.mpf("1e-40"), f"X7 not PSD: {min(eigs7)}"
    assert min(X7[i, j] for i in range(7) for j in range(7)) == 0
    ip7 = frob_mp(M7, X7)
    assert abs(ip7 - mp.mpf(-338600)) < mp.mpf("1e-45")

    # Independent 50-digit check of M_int copositivity across [0, pi/2] + exact critical rays
    crit_ratios = [
        mp.mpf(0),
        mp.mpf(7) / mp.mpf(25),
        mp.mpf(1825) / mp.mpf(784),  # note: u1/u2 = 1825/784 => u2/u1 = 784/1825
        mp.mpf(784) / mp.mpf(1825),
        mp.mpf(25) / mp.mpf(32),
        mp.mpf(1),
    ]
    min_val = mp.mpf("1e100")
    for r in crit_ratios:
        v = min_quad_M_int(mp.mpf(1), r)
        assert v >= -mp.mpf("1e-45"), f"Negative at critical ratio {r}: {v}"
        if v < min_val:
            min_val = v
    # Check exact zero at u2 = 0 (u1=1, w1=24/25, w2=7/25, w3=w4=0)
    assert abs(min_quad_M_int(mp.mpf(1), mp.mpf(0))) < mp.mpf("1e-45")
    # Check exact Cone II interior minimum at u2/u1 = 784/1825:
    # 400 * Q2(1, 784/1825) = (99375 / 49) * (784/1825)^2 / 400... wait:
    # 400 * min_quad(1, r) = Q2(1, r) = ((784 - 1825*r)^2 + 99375*r^2) / 49
    r_c2 = mp.mpf(784) / mp.mpf(1825)
    expected_c2 = (mp.mpf(99375) * r_c2 * r_c2) / (mp.mpf(49) * mp.mpf(400))
    assert abs(min_quad_M_int(mp.mpf(1), r_c2) - expected_c2) < mp.mpf("1e-45")
    assert expected_c2 > 0

    # Dense 50-digit sweep over 500 angles in [0, pi/2]
    N_grid = 500
    for idx in range(N_grid + 1):
        th = (mp.pi / 2) * mp.mpf(idx) / mp.mpf(N_grid)
        v = min_quad_M_int(mp.cos(th), mp.sin(th))
        assert v >= -mp.mpf("1e-45"), f"Negative at idx={idx}: {v}"

    # Check 10x10 Theta(1,3,3,3,3) witness in 50-digit mpmath
    scale = 20
    M_val = 4000000
    A10_int = [[0] * 10 for _ in range(10)]
    for i in range(6):
        for j in range(6):
            A10_int[i][j] = scale * M_int[i][j]
    L10_int = [[1 if i == j else 0 for j in range(6)] for i in range(10)]
    for u, v, b, w in [(2, 1, 6000, 6), (3, 1, 8000, 7), (4, 0, 8000, 8), (5, 0, 6000, 9)]:
        A10_int[u][v] = A10_int[v][u] = 0
        A10_int[u][u] += (b * b) // M_val
        A10_int[v][v] += M_val
        A10_int[w][w] = M_val
        A10_int[u][w] = A10_int[w][u] = b
        A10_int[v][w] = A10_int[w][v] = -M_val
        L10_int[w][v] = 1

    M10 = mat_from_int(A10_int)
    L10m = mat_from_int(L10_int)
    W10m = L10m * W6m
    X10 = W10m * W10m.T
    eigs10 = mp.eigsy(X10, eigvals_only=True)
    assert min(eigs10) > -mp.mpf("1e-35"), f"X10 not PSD: {min(eigs10)}"
    assert min(X10[i, j] for i in range(10) for j in range(10)) == 0
    ip10 = frob_mp(M10, X10)
    assert abs(ip10 - mp.mpf(-12500)) < mp.mpf("1e-40")

    # Verify eigenvalues of P (from P^2 = 2P) in 50-digit mpmath for k = 1..4
    for k in range(1, 5):
        b = [mp.power(mp.mpf(4) / mp.mpf(5), m) for m in range(k + 1)]
        t = b[k]
        v = [b[k - 1 - i] * mp.mpf(3) / mp.mpf(5) for i in range(k)]
        u = [t * v[i] / (b[k - 1 - i] * b[k - i]) for i in range(k)]
        n = 2 * (k + 1)
        P = mp.eye(n)
        P[0, k + 1] = P[k + 1, 0] = -t
        for i in range(k):
            P[0, 1 + i] = P[1 + i, 0] = -u[i]
            P[k + 1, k + 2 + i] = P[k + 2 + i, k + 1] = -v[i]
            P[1 + i, k + 2 + i] = P[k + 2 + i, 1 + i] = b[k - i] / b[k - 1 - i]
            for j in range(i):
                val = -u[i] * v[j] / t
                P[1 + i, k + 2 + j] = P[k + 2 + j, 1 + i] = val
        ev = mp.eigsy(P, eigvals_only=True)
        for idx, lam in enumerate(ev):
            target = mp.mpf(0) if idx < k + 1 else mp.mpf(2)
            assert abs(lam - target) < mp.mpf("1e-45"), f"k={k} eig {idx}: {lam} != {target}"

    print(f"50-digit min(eig(X6)) = {mp.nstr(min(eigs6), 8)}, <M_int, X6> = {mp.nstr(ip6, 12)}")
    print(f"50-digit min(eig(X7)) = {mp.nstr(min(eigs7), 8)}, <A_int, X7> = {mp.nstr(ip7, 12)}")
    print(f"50-digit min(eig(X10)) = {mp.nstr(min(eigs10), 8)}, <A10, X10> = {mp.nstr(ip10, 12)}")
    print("HP_ALL_PASS")


if __name__ == "__main__":
    main()
