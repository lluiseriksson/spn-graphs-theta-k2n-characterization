"""
Pytest verification suite (with adversarial negative controls) for SPN graph theorems.
Run with: pytest -W error
"""
from fractions import Fraction
from pathlib import Path
import sys
import pytest

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "verify"))

import verify_zero_float as vzf


def quad_form(A, x):
    n = len(A)
    return sum(A[i][j] * x[i] * x[j] for i in range(n) for j in range(n))


def test_ast_zero_float_gate():
    sig = vzf.check_ast_zero_float(ROOT / "verify" / "verify_zero_float.py")
    assert sig == (0, 0, 0)


def test_t6_and_k25_exact_witnesses():
    vzf.verify_t6_and_k25()


def test_theta_13333_all_M_witness():
    vzf.verify_theta_13333_all_M()


def test_subdivisions_and_apex_splitting():
    vzf.verify_subdivisions_and_apex_splitting()


def test_orthogonal_projection_allM():
    vzf.verify_orthogonal_projection_allM()


def test_t5_subdivision_combinatorics():
    vzf.verify_t5_subdivision_combinatorics()


# ---------------------------------------------------------------------------
# Adversarial negative controls
# ---------------------------------------------------------------------------
def test_adversarial_breaking_copositivity_of_M_int():
    """Perturbing (0,1) from -361 to -362 or (0,2) from -384 to -385 MUST break copositivity."""
    M_bad = [row[:] for row in vzf.M_INT]
    M_bad[0][2] = M_bad[2][0] = -385
    # Test ray y = (25, 0, 24, 7, 0, 0) >= 0 (exact zero of M_INT!)
    y_zero = [25, 0, 24, 7, 0, 0]
    assert quad_form(vzf.M_INT, y_zero) == 0
    assert quad_form(M_bad, y_zero) < 0


def test_adversarial_breaking_A_int_by_wrong_sign_lift():
    """Flipping the sign of the rank-1 lifting edge (0,6) from -380 to +380 destroys non-SPN certificate."""
    A_bad = [row[:] for row in vzf.A_INT]
    A_bad[0][6] = A_bad[6][0] = 380
    X7 = vzf.mat_mul(vzf.W7, vzf.mat_T(vzf.W7))
    assert vzf.frob_inner(A_bad, X7) > 0


def test_adversarial_T5_principal_submatrix_is_SPN():
    """Deleting any apex from M_INT leaves a 5x5 principal submatrix on T_5, which MUST satisfy <M_sub, X_sub> >= 0."""
    X6 = vzf.mat_mul(vzf.W6, vzf.mat_T(vzf.W6))
    for drop in range(2, 6):
        keep = [i for i in range(6) if i != drop]
        M_sub = [[vzf.M_INT[i][j] for j in keep] for i in keep]
        X_sub = [[X6[i][j] for j in keep] for i in keep]
        # Verify M_sub has T_5 graph (10 edges on 5 vertices: wait, T_5 has 1 + 2*3 = 7 edges!)
        edges = sum(1 for a in range(5) for b in range(a + 1, 5) if M_sub[a][b] != 0)
        assert edges == 7
        # Since T_5 is SPN (Shaked-Monderer 2018), EVERY DNN 5x5 matrix X_sub must have <M_sub, X_sub> >= 0!
        assert vzf.frob_inner(M_sub, X_sub) >= 0


def test_adversarial_K24_principal_submatrix_is_SPN():
    """Deleting any apex from A_INT leaves a 6x6 principal submatrix on K_{2,4}, which is SPN."""
    X7 = vzf.mat_mul(vzf.W7, vzf.mat_T(vzf.W7))
    for drop in range(2, 7):
        keep = [i for i in range(7) if i != drop]
        A_sub = [[vzf.A_INT[i][j] for j in keep] for i in keep]
        X_sub = [[X7[i][j] for j in keep] for i in keep]
        edges = sum(1 for a in range(6) for b in range(a + 1, 6) if A_sub[a][b] != 0)
        assert edges == 8  # K_{2,4} has 8 edges
        assert vzf.frob_inner(A_sub, X_sub) >= 0


def test_adversarial_positive_subdivision_too_small_M_fails_dual():
    """If M_val in Positive-Edge Subdivision Lemma is too small (e.g., 100000 instead of 4000000),
    the lifted certificate X10 fails to be negative (demonstrating the necessity of large M)."""
    scale = 20
    M_small = 100000
    A10 = [[0] * 10 for _ in range(10)]
    for i in range(6):
        for j in range(6):
            A10[i][j] = scale * vzf.M_INT[i][j]
    L10 = [[1 if i == j else 0 for j in range(6)] for i in range(10)]
    for u, v, b, w in [(2, 1, 6000, 6), (3, 1, 8000, 7), (4, 0, 8000, 8), (5, 0, 6000, 9)]:
        A10[u][v] = A10[v][u] = 0
        A10[u][u] += Fraction(b * b, M_small)
        A10[v][v] += M_small
        A10[w][w] = M_small
        A10[u][w] = A10[w][u] = b
        A10[v][w] = A10[w][v] = -M_small
        L10[w][v] = 1
    W10 = vzf.mat_mul(L10, vzf.W6)
    X10 = vzf.mat_mul(W10, vzf.mat_T(W10))
    assert vzf.frob_inner(A10, X10) > 0


def test_adversarial_invalid_negative_subdivision_raises():
    """Attempting to apply subdivide_neg_edge_Z to a positive edge MUST fail assertion."""
    with pytest.raises(AssertionError):
        vzf.subdivide_neg_edge_Z(vzf.M_INT, vzf.W6, 0, 4)  # entry (0,4) = +400 > 0
