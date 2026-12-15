#!/usr/bin/env python3
"""
Zero-float exact-arithmetic verification suite (AST 0,0,0) for:
  - Explicit integer non-SPN matrices on T_6, K_{2,5}, and Theta(1,3,3,3,3)_{(-,M,M,M,M)}
  - Elementary 3-cone polynomial-SOS copositivity identities over Z
  - Exact rank-3 integer Gram DNN dual certificates X = W W^T >= 0
  - Quantitative rank-1 negative-edge subdivision lifting & Cauchy-Schwarz apex splitting
  - Exact orthogonal-projection (P^2 = 2P) SPN factorization on the (k+1)-zero boundary
    of Theta(1,3,...,3)_{(-,M,...,M)} for k = 1, 2, 3, 4, 5
  - Combinatorial verification of the T_5-subdivision reduction and Hildebrand S(theta)
    incompatibility for same-side Theta(1,2,2,3)
"""
import ast
from fractions import Fraction
from itertools import permutations
from pathlib import Path


def mat_mul(A, B):
    m = len(A)
    k = len(B)
    n = len(B[0])
    return [[sum(A[i][t] * B[t][j] for t in range(k)) for j in range(n)] for i in range(m)]


def mat_T(A):
    return [[A[i][j] for i in range(len(A))] for j in range(len(A[0]))]


def frob_inner(A, B):
    return sum(A[i][j] * B[i][j] for i in range(len(A)) for j in range(len(A[0])))


def check_symmetric(A):
    n = len(A)
    for i in range(n):
        assert len(A[i]) == n
        for j in range(n):
            assert A[i][j] == A[j][i], f"Asymmetry at ({i},{j})"


def check_ast_zero_float(filepath: Path):
    tree = ast.parse(filepath.read_text(encoding="utf-8"))
    float_lits = 0
    float_calls = 0
    float_imports = 0
    banned_modules = {"math", "cmath", "numpy", "scipy", "mpmath", "decimal", "statistics"}
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            float_lits += 1
        elif isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id == "float":
                float_calls += 1
        elif isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name.split(".")[0] in banned_modules:
                    float_imports += 1
        elif isinstance(node, ast.ImportFrom):
            if node.module and node.module.split(".")[0] in banned_modules:
                float_imports += 1
    assert (float_lits, float_calls, float_imports) == (0, 0, 0), (
        f"AST check failed: {(float_lits, float_calls, float_imports)}"
    )
    return (float_lits, float_calls, float_imports)


# ---------------------------------------------------------------------------
# 1. Exact integer T_6 matrix M_int and rank-3 integer Gram dual W6
# ---------------------------------------------------------------------------
M_INT = [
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

X6_EXPECTED = [
    [4581, 1989, 3330, 576, 0, 666],
    [1989, 4581, 666, 0, 576, 3330],
    [3330, 666, 2746, 593, 1, 8],
    [576, 0, 593, 181, 53, 1],
    [0, 576, 1, 53, 181, 593],
    [666, 3330, 8, 1, 593, 2746],
]

# ---------------------------------------------------------------------------
# 2. Exact integer K_{2,5} matrix A_int and rank-3 integer Gram dual W7
# ---------------------------------------------------------------------------
A_INT = [
    [761, 0, -384, -112, 400, 300, -380],
    [0, 761, 300, 400, -112, -384, -380],
    [-384, 300, 400, 0, 0, 0, 0],
    [-112, 400, 0, 400, 0, 0, 0],
    [400, -112, 0, 0, 400, 0, 0],
    [300, -384, 0, 0, 0, 400, 0],
    [-380, -380, 0, 0, 0, 0, 400],
]

L_INT = [
    [20, 0, 0, 0, 0, 0],
    [0, 20, 0, 0, 0, 0],
    [0, 0, 20, 0, 0, 0],
    [0, 0, 0, 20, 0, 0],
    [0, 0, 0, 0, 20, 0],
    [0, 0, 0, 0, 0, 20],
    [19, 19, 0, 0, 0, 0],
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


def verify_t6_and_k25():
    check_symmetric(M_INT)
    check_symmetric(A_INT)

    # Check exact graph T_6: edges = {(0,1)} U {(0,k),(1,k) : k=2..5}
    t6_edges = {(0, 1)} | {(b, k) for b in (0, 1) for k in range(2, 6)}
    for i in range(6):
        assert M_INT[i][i] == 400
        for j in range(i + 1, 6):
            if (i, j) in t6_edges:
                assert M_INT[i][j] != 0
            else:
                assert M_INT[i][j] == 0

    # Check tau-symmetry (0<->1, 2<->5, 3<->4)
    tau = [1, 0, 5, 4, 3, 2]
    for i in range(6):
        for j in range(6):
            assert M_INT[tau[i]][tau[j]] == M_INT[i][j]

    # Check every one of the 5 internally disjoint 1-2 paths of T_6 has a negative edge
    assert M_INT[0][1] < 0
    for k in range(2, 6):
        assert M_INT[0][k] < 0 or M_INT[1][k] < 0

    # Check X6 = W6 W6^T >= 0 and <M_INT, X6> = -3386
    X6 = mat_mul(W6, mat_T(W6))
    assert X6 == X6_EXPECTED
    assert min(X6[i][j] for i in range(6) for j in range(6)) == 0
    ip6 = frob_inner(M_INT, X6)
    assert ip6 == -3386

    # Verify exact 3-cone polynomial identities for 400 * y^T M_INT y (WLOG u1 >= u2 >= 0)
    def poly_sub(p, q):
        return tuple(a - b for a, b in zip(p, q))

    def sq_lin(a, b):
        return (a * a, 2 * a * b, b * b)

    base = (160000, -288800, 160000)
    L1_sq = sq_lin(384, -300)
    L2_sq = sq_lin(112, -400)
    L4_sq = sq_lin(-300, 384)

    # Cone I (active {1, 2}): 0 <= 25 u2 <= 7 u1
    Q1 = poly_sub(poly_sub(base, L1_sq), L2_sq)
    assert Q1 == (0, 31200, -90000), f"Q1={Q1}"
    # Exact algebraic identity: Q1 = 1200 * u2 * (5 u1 + 3 * (7 u1 - 25 u2))
    assert (0, 1200 * (5 + 21), 1200 * (-75)) == Q1

    # Cone II (active {1}): 7 u1 <= 25 u2 and 32 u2 <= 25 u1
    Q2 = poly_sub(base, L1_sq)
    assert Q2 == (12544, -58400, 70000), f"Q2={Q2}"
    # Exact SOS identity: 49 * Q2 = (784 u1 - 1825 u2)^2 + 99375 u2^2
    lhs_Q2 = tuple(49 * c for c in Q2)
    rhs_Q2 = (784 * 784, -2 * 784 * 1825, 1825 * 1825 + 99375)
    assert lhs_Q2 == rhs_Q2, f"{lhs_Q2} != {rhs_Q2}"

    # Cone III (active {1, 4}): 25 u1 <= 32 u2 <= 32 u1
    # p = 32 u2 - 25 u1 >= 0, q = u1 - u2 >= 0
    Q3 = poly_sub(poly_sub(base, L1_sq), L4_sq)
    assert Q3 == (-77456, 172000, -77456), f"Q3={Q3}"
    # Exact positive-combination identity: 49 * Q3 = 17088 p^2 + 974016 p q + 9875056 q^2
    p_sq = sq_lin(-25, 32)
    pq = (-25 * 1, -25 * (-1) + 32 * 1, 32 * (-1))
    q_sq = sq_lin(1, -1)
    lhs_Q3 = tuple(49 * c for c in Q3)
    rhs_Q3 = tuple(
        17088 * p_sq[k] + 974016 * pq[k] + 9875056 * q_sq[k] for k in range(3)
    )
    assert lhs_Q3 == rhs_Q3, f"{lhs_Q3} != {rhs_Q3}"

    # Check exact graph K_{2,5} for A_INT
    k25_edges = {(b, k) for b in (0, 1) for k in range(2, 7)}
    for i in range(7):
        assert A_INT[i][i] > 0
        for j in range(i + 1, 7):
            if (i, j) in k25_edges:
                assert A_INT[i][j] != 0
            else:
                assert A_INT[i][j] == 0

    # Check A_INT = [M_INT, 0; 0, 0] + v v^T where v = (-19, -19, 0, 0, 0, 0, 20)
    v_lift = [-19, -19, 0, 0, 0, 0, 20]
    for i in range(7):
        for j in range(7):
            m_part = M_INT[i][j] if (i < 6 and j < 6) else 0
            assert A_INT[i][j] == m_part + v_lift[i] * v_lift[j]

    # Check L_INT^T A_INT L_INT == 400 * M_INT
    lift_check = mat_mul(mat_T(L_INT), mat_mul(A_INT, L_INT))
    for i in range(6):
        for j in range(6):
            assert lift_check[i][j] == 400 * M_INT[i][j]

    # Check W7 == (1/2) * L_INT * W6
    LW6 = mat_mul(L_INT, W6)
    for i in range(7):
        for j in range(3):
            assert LW6[i][j] == 2 * W7[i][j]

    X7 = mat_mul(W7, mat_T(W7))
    assert min(X7[i][j] for i in range(7) for j in range(7)) == 0
    ip7 = frob_inner(A_INT, X7)
    assert ip7 == -338600
    print("[PASS] T_6 and K_{2,5} exact integer matrices, 3-cone SOS identities, and rank-3 Gram duals")


# ---------------------------------------------------------------------------
# 3. Exact 10x10 integer non-SPN witness on Theta(1,3,3,3,3)_{(-,M,M,M,M)}
#    via our Positive-Edge Subdivision Reduction Lemma!
# ---------------------------------------------------------------------------
def build_theta_13333_all_M():
    scale = 20
    M_val = 4000000
    A10 = [[0] * 10 for _ in range(10)]
    for i in range(6):
        for j in range(6):
            A10[i][j] = scale * M_INT[i][j]
    pos_edges = [
        (2, 1, 6000, 6),
        (3, 1, 8000, 7),
        (4, 0, 8000, 8),
        (5, 0, 6000, 9),
    ]
    L10 = [[1 if i == j else 0 for j in range(6)] for i in range(10)]
    for u, v, b, w in pos_edges:
        assert A10[u][v] == b
        assert (b * b) % M_val == 0
        diag_inc = (b * b) // M_val
        A10[u][v] = 0
        A10[v][u] = 0
        A10[u][u] += diag_inc
        A10[v][v] += M_val
        A10[w][w] = M_val
        A10[u][w] = b
        A10[w][u] = b
        A10[v][w] = -M_val
        A10[w][v] = -M_val
        L10[w][v] = 1
    return A10, L10, pos_edges, scale, M_val


def verify_theta_13333_all_M():
    A10, L10, pos_edges, scale, M_val = build_theta_13333_all_M()
    check_symmetric(A10)
    assert [A10[i][i] for i in range(10)] == [
        8008000, 8008000, 8009, 8016, 8016, 8009, 4000000, 4000000, 4000000, 4000000
    ]

    expected_neg = {(0, 1), (0, 2), (1, 6), (0, 3), (1, 7), (0, 8), (1, 4), (0, 9), (1, 5)}
    expected_pos = {(2, 6), (3, 7), (4, 8), (5, 9)}
    for i in range(10):
        assert A10[i][i] > 0
        for j in range(i + 1, 10):
            if (i, j) in expected_neg:
                assert A10[i][j] < 0
            elif (i, j) in expected_pos:
                assert A10[i][j] > 0
            else:
                assert A10[i][j] == 0

    pulled = mat_mul(mat_T(L10), mat_mul(A10, L10))
    diag_extra = [0, 0, 9, 16, 16, 9]
    for i in range(6):
        for j in range(6):
            want = scale * M_INT[i][j] + (diag_extra[i] if i == j else 0)
            assert pulled[i][j] == want

    for i in range(10):
        for j in range(10):
            base_ij = scale * M_INT[i][j] if (i < 6 and j < 6) else 0
            rhs = 0
            for u, v, b, w in pos_edges:
                vec = [0] * 10
                vec[w] = M_val
                vec[v] = -M_val
                vec[u] = b
                rhs += vec[i] * vec[j]
            assert M_val * (A10[i][j] - base_ij) == rhs

    W10 = mat_mul(L10, W6)
    X10 = mat_mul(W10, mat_T(W10))
    assert min(X10[i][j] for i in range(10) for j in range(10)) == 0
    ip10 = frob_inner(A10, X10)
    assert ip10 == -12500
    print("[PASS] 10x10 integer Theta(1,3,3,3,3)_{(-,M,M,M,M)} witness (<A10,X10> = -12500)")


# ---------------------------------------------------------------------------
# 4. Quantitative Z-subdivision lifts & Cauchy-Schwarz apex splitting
# ---------------------------------------------------------------------------
def subdivide_neg_edge_Z(A, W, i_idx, j_idx):
    """
    Pure-integer rank-1 negative-edge subdivision:
    Given A[i][j] = -c < 0, A_hat = [A, 0; 0, 0] + c (e_w - e_i - e_j)(e_w - e_i - e_j)^T.
    Lifting L sets x_w = x_i + x_j (all 0/1 entries!), preserving L^T A_hat L == A identically.
    """
    n = len(A)
    c = -A[i_idx][j_idx]
    assert c > 0
    A_hat = [[0] * (n + 1) for _ in range(n + 1)]
    for p in range(n):
        for q in range(n):
            A_hat[p][q] = A[p][q]
    vec = [0] * (n + 1)
    vec[n] = 1
    vec[i_idx] = -1
    vec[j_idx] = -1
    for p in range(n + 1):
        for q in range(n + 1):
            A_hat[p][q] += c * vec[p] * vec[q]
    assert A_hat[i_idx][j_idx] == 0
    assert A_hat[n][i_idx] == -c and A_hat[n][j_idx] == -c and A_hat[n][n] == c
    W_hat = [row[:] for row in W] + [
        [W[i_idx][col] + W[j_idx][col] for col in range(len(W[0]))]
    ]
    X_hat = mat_mul(W_hat, mat_T(W_hat))
    assert min(X_hat[p][q] for p in range(n + 1) for q in range(n + 1)) >= 0
    assert frob_inner(A_hat, X_hat) == frob_inner(A, mat_mul(W, mat_T(W)))
    return A_hat, W_hat


def verify_subdivisions_and_apex_splitting():
    # Subdivide ALL FIVE paths of M_INT -> Theta(2,3,3,3,3) (11 vertices)
    # and subdivide (0,6) -> Theta(3,3,3,3,3) (12 vertices)
    A_cur, W_cur = M_INT, W6
    for (u, v) in [(0, 1), (0, 2), (0, 3), (1, 4), (1, 5)]:
        A_cur, W_cur = subdivide_neg_edge_Z(A_cur, W_cur, u, v)
    assert len(A_cur) == 11
    assert frob_inner(A_cur, mat_mul(W_cur, mat_T(W_cur))) == -3386
    A_cur2, W_cur2 = subdivide_neg_edge_Z(A_cur, W_cur, 0, 6)
    assert len(A_cur2) == 12
    assert frob_inner(A_cur2, mat_mul(W_cur2, mat_T(W_cur2))) == -3386

    # Verify Cauchy-Schwarz apex splitting on K_{2, r+k+m} for sample triples (r, k, m) >= (1, 2, 2)
    for (r, k, m) in [(1, 2, 2), (2, 2, 2), (1, 3, 2), (2, 3, 4), (3, 4, 3)]:
        s1 = k - 1
        s2 = m - 1
        n = 2 + r + k + m
        A_sp = [[0] * n for _ in range(n)]
        A_sp[0][0] = 761 * r
        A_sp[1][1] = 761 * r
        idx = 2
        idx_s1 = list(range(idx, idx + s1))
        for p in idx_s1:
            A_sp[p][p] = 400 * s1 * r
            A_sp[0][p] = A_sp[p][0] = -384 * r
            A_sp[1][p] = A_sp[p][1] = 300 * r
        idx += s1
        p3 = idx
        A_sp[p3][p3] = 400 * r
        A_sp[0][p3] = A_sp[p3][0] = -112 * r
        A_sp[1][p3] = A_sp[p3][1] = 400 * r
        idx += 1
        p4 = idx
        A_sp[p4][p4] = 400 * r
        A_sp[0][p4] = A_sp[p4][0] = 400 * r
        A_sp[1][p4] = A_sp[p4][1] = -112 * r
        idx += 1
        idx_s2 = list(range(idx, idx + s2))
        for p in idx_s2:
            A_sp[p][p] = 400 * s2 * r
            A_sp[0][p] = A_sp[p][0] = 300 * r
            A_sp[1][p] = A_sp[p][1] = -384 * r
        idx += s2
        idx_r = list(range(idx, idx + r))
        for p in idx_r:
            A_sp[p][p] = 400
            A_sp[0][p] = A_sp[p][0] = -380
            A_sp[1][p] = A_sp[p][1] = -380
        idx += r
        assert idx == n

        L_sp = [[0] * 7 for _ in range(n)]
        L_sp[0][0] = s1 * s2
        L_sp[1][1] = s1 * s2
        for p in idx_s1:
            L_sp[p][2] = s2
        L_sp[p3][3] = s1 * s2
        L_sp[p4][4] = s1 * s2
        for p in idx_s2:
            L_sp[p][5] = s1
        for p in idx_r:
            L_sp[p][6] = s1 * s2

        pulled = mat_mul(mat_T(L_sp), mat_mul(A_sp, L_sp))
        for p in range(7):
            for q in range(7):
                assert pulled[p][q] == r * (s1 * s2) * (s1 * s2) * A_INT[p][q]

        W_sp = mat_mul(L_sp, W7)
        X_sp = mat_mul(W_sp, mat_T(W_sp))
        assert min(X_sp[p][q] for p in range(n) for q in range(n)) == 0
        assert frob_inner(A_sp, X_sp) == -338600 * r * (s1 * s2) * (s1 * s2)

    print("[PASS] Quantitative Z-subdivision lifts & Cauchy-Schwarz apex splitting on K_{2,r+k+m}")


# ---------------------------------------------------------------------------
# 5. Exact orthogonal-projection (P^2 = 2P) theorem on the (k+1)-zero boundary
#    of Theta(1,3,...,3)_{(-,M,...,M)} for k = 1, 2, 3, 4, 5
# ---------------------------------------------------------------------------
def verify_orthogonal_projection_allM():
    for k in range(1, 6):
        b = [Fraction(4, 5) ** m for m in range(k + 1)]
        t = b[k]
        v = [b[k - 1 - i] * Fraction(3, 5) for i in range(k)]
        u = [t * v[i] / (b[k - 1 - i] * b[k - i]) for i in range(k)]
        for i in range(k - 1):
            assert u[i] / v[i] > u[i + 1] / v[i + 1]
        for m in range(k + 1):
            alpha_m = Fraction(1) - sum(u[i] * u[i] for i in range(k - m))
            beta_m = Fraction(1) - sum(v[i] * v[i] for i in range(k - m, k))
            assert beta_m == b[m] * b[m]
            assert alpha_m * beta_m == t * t

        B = [[Fraction(0)] * k for _ in range(k)]
        for i in range(k):
            B[i][i] = b[k - i] / b[k - 1 - i]
            assert Fraction(0) < B[i][i] < Fraction(1)
            for j in range(i):
                B[i][j] = -u[i] * v[j] / t
                assert B[i][j] < 0

        n = 2 * (k + 1)
        P = [[Fraction(0)] * n for _ in range(n)]
        for i in range(n):
            P[i][i] = Fraction(1)
        for i in range(k):
            P[0][1 + i] = P[1 + i][0] = -u[i]
            P[k + 1][k + 2 + i] = P[k + 2 + i][k + 1] = -v[i]
        P[0][k + 1] = P[k + 1][0] = -t
        for i in range(k):
            for j in range(k):
                P[1 + i][k + 2 + j] = B[i][j]
                P[k + 2 + j][1 + i] = B[i][j]

        P2 = mat_mul(P, P)
        for i in range(n):
            for j in range(n):
                assert P2[i][j] == 2 * P[i][j], f"P^2 != 2P at k={k}, ({i},{j})"

        for i in range(k):
            assert Fraction(1) - B[i][i] > 0
            for j in range(i):
                assert -B[i][j] > 0

    print("[PASS] Exact P^2 = 2P orthogonal-projection factorization on AllM-k for k = 1..5")


# ---------------------------------------------------------------------------
# 6. Combinatorial verification of Hildebrand S(theta) incompatibility for
#    same-side Theta(1,2,2,3)
# ---------------------------------------------------------------------------
def verify_t5_subdivision_combinatorics():
    pos_B = {frozenset(("a", "v")), frozenset(("b", "v")), frozenset(("c", "d"))}
    zeros_B = {frozenset(("d", "a")), frozenset(("d", "b"))}
    pos_S = {frozenset((0, 2)), frozenset((2, 4)), frozenset((1, 3))}
    kill_edges = {frozenset((0, 1)), frozenset((3, 4))}

    verts = ("v", "a", "b", "c", "d")
    iso_count = 0
    for perm in permutations(range(5)):
        mp = dict(zip(verts, perm))
        mapped_pos = {frozenset((mp[x], mp[y])) for (x, y) in pos_B}
        if mapped_pos == pos_S:
            iso_count += 1
            mapped_zeros = {frozenset((mp[x], mp[y])) for (x, y) in zeros_B}
            assert len(mapped_zeros & kill_edges) >= 1, f"Failed for {mp}"
    assert iso_count == 4
    print(f"[PASS] All {iso_count} graph isomorphisms of G_+(B) -> G_+(S(theta)) hit (1,2) or (4,5)")


if __name__ == "__main__":
    ast_sig = check_ast_zero_float(Path(__file__))
    print(f"[PASS] AST zero-float signature: {ast_sig}")
    verify_t6_and_k25()
    verify_theta_13333_all_M()
    verify_subdivisions_and_apex_splitting()
    verify_orthogonal_projection_allM()
    verify_t5_subdivision_combinatorics()
    print("VERIFY_ZERO_FLOAT_ALL_PASS")
