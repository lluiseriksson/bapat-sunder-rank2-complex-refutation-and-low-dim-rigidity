"""56 adversarial tests for Paper 127 (zero-float AST audit, exact Z[i] verification, manifest)."""

from __future__ import annotations

import ast
import hashlib
import json
import sys
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "verification"))

import verify_bapat_sunder_rank2 as V  # noqa: E402

CERT_DIR = ROOT / "certificates"
VERIFIER_PATH = ROOT / "verification" / "verify_bapat_sunder_rank2.py"
LEAN_PATH = ROOT / "lean" / "BapatSunderRank2.lean"


# ---------------------------------------------------------------------------
# 1. Zero-Float AST Audit & Governance Integrity (Tests 1-8)
# ---------------------------------------------------------------------------

def test_01_ast_no_float_literals():
    tree = ast.parse(VERIFIER_PATH.read_text(encoding="utf-8"))
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant):
            assert not isinstance(node.value, float), f"Float literal found: {node.value}"


def test_02_ast_no_true_division():
    tree = ast.parse(VERIFIER_PATH.read_text(encoding="utf-8"))
    for node in ast.walk(tree):
        if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Div):
            # Allow pathlib Path / str only
            assert isinstance(node.right, (ast.Constant, ast.Name)) and not isinstance(
                getattr(node.right, "value", None), (int, float)
            ), "Numeric true division '/' prohibited in verifier"


def test_03_ast_no_pow_operator():
    tree = ast.parse(VERIFIER_PATH.read_text(encoding="utf-8"))
    for node in ast.walk(tree):
        if isinstance(node, ast.BinOp):
            assert not isinstance(node.op, ast.Pow), "Exponentiation '**' prohibited; use ipow"


def test_04_ast_no_float_or_math_imports():
    tree = ast.parse(VERIFIER_PATH.read_text(encoding="utf-8"))
    forbidden = {"math", "numpy", "scipy", "cmath", "decimal"}
    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            for a in node.names:
                assert a.name.split(".")[0] not in forbidden
        elif isinstance(node, ast.ImportFrom) and node.module:
            assert node.module.split(".")[0] not in forbidden


def test_05_ast_no_float_calls_or_limit_denominator():
    src = VERIFIER_PATH.read_text(encoding="utf-8")
    tree = ast.parse(src)
    for node in ast.walk(tree):
        if isinstance(node, ast.Attribute):
            assert node.attr != "limit_denominator"
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Name):
            assert node.func.id not in {"float", "complex", "pow"}


def test_06_manifest_count_and_sha256():
    manifest = json.loads((CERT_DIR / "MANIFEST.json").read_text(encoding="utf-8"))
    assert manifest["paper"] == 127
    assert manifest["certificate_count"] == 16
    assert len(manifest["sha256"]) == 16
    for fname, expected in manifest["sha256"].items():
        data = (CERT_DIR / fname).read_bytes()
        assert hashlib.sha256(data).hexdigest() == expected


def test_07_lean_file_20_theorems_no_sorry_no_grind():
    import re
    src = LEAN_PATH.read_text(encoding="utf-8")
    assert src.count("\ntheorem thm") == 20
    code_only = re.sub(r"/-.*?-/", "", src, flags=re.S)
    code_only = re.sub(r"--[^\n]*", "", code_only)
    assert "sorry" not in code_only
    assert "grind" not in code_only
    assert "axiom " not in code_only


def test_08_all_16_cert_files_valid_json():
    manifest = json.loads((CERT_DIR / "MANIFEST.json").read_text(encoding="utf-8"))
    for fname in manifest["sha256"]:
        obj = json.loads((CERT_DIR / fname).read_text(encoding="utf-8"))
        assert isinstance(obj, dict) and len(obj) > 0


# ---------------------------------------------------------------------------
# 2. Gaussian-Integer Ring & Cauchy-Binet ESP Identities (Tests 9-20)
# ---------------------------------------------------------------------------

def test_09_gauss_ring_associativity_commutativity():
    a, b, c = (3, -2), (-1, 5), (2, 4)
    assert V.gmul(a, b) == V.gmul(b, a)
    assert V.gmul(V.gmul(a, b), c) == V.gmul(a, V.gmul(b, c))
    assert V.gnorm2(V.gmul(a, b)) == V.gnorm2(a) * V.gnorm2(b)


def test_10_esp_vs_ryser_n2():
    uv = [((1, 2), (-1, 1)), ((2, -1), (3, 0))]
    p1, F1 = V.rank2_esp_per_and_F(uv)
    p2, F2 = V.ryser_per_and_F(V.build_rank2_matrix(uv))
    assert p1 == p2 and F1 == F2


def test_11_esp_vs_ryser_n3():
    uv = [((1, 1), (2, -1)), ((-1, 2), (0, 3)), ((2, 0), (-1, 1))]
    p1, F1 = V.rank2_esp_per_and_F(uv)
    p2, F2 = V.ryser_per_and_F(V.build_rank2_matrix(uv))
    assert p1 == p2 and F1 == F2


def test_12_esp_vs_ryser_n4_with_zeros():
    uv = [((0, 0), (2, 1)), ((1, -1), (0, 0)), ((1, 2), (-1, 3)), ((2, 0), (1, -2))]
    p1, F1 = V.rank2_esp_per_and_F(uv)
    p2, F2 = V.ryser_per_and_F(V.build_rank2_matrix(uv))
    assert p1 == p2 and F1 == F2


def test_13_esp_vs_ryser_n5():
    uv = [((1, 0), (2, -1)), ((0, 1), (1, 1)), ((1, -1), (0, 2)), ((2, 0), (-1, 0)), ((1, 1), (1, -2))]
    p1, F1 = V.rank2_esp_per_and_F(uv)
    p2, F2 = V.ryser_per_and_F(V.build_rank2_matrix(uv))
    assert p1 == p2 and F1 == F2


def test_14_esp_vs_ryser_n6():
    uv = [((1, 0), (1, 2)), ((2, 1), (-1, 0)), ((0, 1), (2, -1)), ((1, -1), (1, 1)), ((1, 0), (-2, 1)), ((2, 0), (0, -1))]
    p1, F1 = V.rank2_esp_per_and_F(uv)
    p2, F2 = V.ryser_per_and_F(V.build_rank2_matrix(uv))
    assert p1 == p2 and F1 == F2


def test_15_row_sum_eigenpair_all_n2_to_n7():
    c1 = json.loads((CERT_DIR / "cert01_esp_vs_ryser_n2_to_n7.json").read_text(encoding="utf-8"))
    assert len(c1["cases"]) == 6
    for row in c1["cases"]:
        assert row["esp_matches_ryser"] and row["row_sum_ok"] and row["per_A"] > 0


def test_16_diagonal_congruence_scaling_n4():
    c2 = json.loads((CERT_DIR / "cert02_diagonal_congruence_invariance.json").read_text(encoding="utf-8"))
    assert c2["per_DADstar"] == c2["det_D_norm2"] * c2["per_A"]
    assert c2["exact_F_scaling"] is True


def test_17_diagonal_congruence_unitary_phase_n8():
    # Multiply each row/col of UV8 by arbitrary unit Gaussian integers {1, -1, i, -i}
    phases = [(1, 0), (0, 1), (-1, 0), (0, -1), (0, 1), (-1, 0), (1, 0), (0, -1)]
    uv8_ph = [(V.gmul(ph, u), V.gmul(ph, v)) for ph, (u, v) in zip(phases, V.UV8)]
    p0, F0 = V.rank2_esp_per_and_F(V.UV8)
    p1, F1 = V.rank2_esp_per_and_F(uv8_ph)
    assert p0 == p1 and F0 == F1


def test_18_rank1_psd_F_equals_per_over_n_J():
    # For A = u u^*, per(A) = n! prod |u_i|^2, F_A = ((n-1)! prod |u_i|^2) J_n = (per(A)/n) J_n
    uv = [((2, 1), (0, 0)), ((-1, 1), (0, 0)), ((1, -2), (0, 0)), ((0, 3), (0, 0))]
    p, F = V.rank2_esp_per_and_F(uv)
    expected = V.factorial(4) * (5 * 2 * 5 * 9)
    assert p == expected
    for i in range(4):
        for j in range(4):
            assert F[i][j] == (expected // 4, 0)


def test_19_F_psd_gram_nonnegativity_random_vectors():
    p, F = V.rank2_esp_per_and_F(V.UV8)
    for w in [
        [(1, 0), (-1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
        [(0, 1), (2, -3), (1, 1), (-2, 0), (3, -1), (0, 2), (-1, -1), (1, 0)],
        [(1, 0)] * 8,
    ]:
        q = V.rayleigh_quad_gauss(F, w)
        assert q >= 0


def test_20_F_all_ones_rayleigh_equals_per_times_n():
    for uv in [V.UV8, V.UV9_S1, V.UV9_GEN, V.UV10_S2]:
        n = len(uv)
        p, F = V.rank2_esp_per_and_F(uv)
        ones = [(1, 0)] * n
        assert V.rayleigh_quad_gauss(F, ones) == p * n


# ---------------------------------------------------------------------------
# 3. Low-Dimensional Rigidity n = 2, 3 & Circulant Spectrum (Tests 21-34)
# ---------------------------------------------------------------------------

def test_21_n2_cert03_exact_rigidity():
    c3 = json.loads((CERT_DIR / "cert03_n2_exact_rigidity.json").read_text(encoding="utf-8"))
    assert len(c3["cases"]) == 12
    for row in c3["cases"]:
        assert row["exact_identity"] and row["gap"] >= 0


def test_22_n2_equality_iff_w1_eq_w2_or_b_eq_0():
    # Diagonal A = diag(3, 5) has b = 0 -> per(A) I_2 - F_A = 0
    A = [[(3, 0), (0, 0)], [(0, 0), (5, 0)]]
    p, F = V.ryser_per_and_F(A)
    assert p == 15 and F == [[(15, 0), (0, 0)], [(0, 0), (15, 0)]]


def test_23_n3_shift_laplacian_cert04():
    c4 = json.loads((CERT_DIR / "cert04_n3_shift_laplacian_identity.json").read_text(encoding="utf-8"))
    assert len(c4["shifts"]) == 5
    for row in c4["shifts"]:
        assert row["exact_shift_laplacian"] is True


def test_24_n3_shift_laplacian_general_rank3_hermitian():
    # Test shift-Laplacian on a full-rank 3x3 Hermitian PSD matrix A_0
    A0 = [[(10, 0), (2, 1), (-1, 2)], [(2, -1), (9, 0), (1, -1)], [(-1, -2), (1, 1), (8, 0)]]
    p0, F0 = V.ryser_per_and_F(A0)
    t = 4
    At = [[V.gadd(A0[i][j], (t, 0)) if i == j else A0[i][j] for j in range(3)] for i in range(3)]
    pt, Ft = V.ryser_per_and_F(At)
    for i in range(3):
        for j in range(3):
            lhs = V.gsub(
                V.gsub((pt, 0) if i == j else (0, 0), Ft[i][j]),
                V.gsub((p0, 0) if i == j else (0, 0), F0[i][j]),
            )
            if i == j:
                deg = sum(V.gnorm2(A0[i][k]) for k in range(3) if k != i)
                assert lhs == (t * deg, 0)
            else:
                assert lhs == (-t * V.gnorm2(A0[i][j]), 0)


def test_25_n3_rank2_perp_collapse_cert05():
    c5 = json.loads((CERT_DIR / "cert05_n3_rank2_perp_collapse.json").read_text(encoding="utf-8"))
    assert len(c5["checks"]) == 3
    for row in c5["checks"]:
        assert row["exact_collapse"] and row["wFw"] <= row["per_wn2"]


def test_26_n3_bapat_sunder_strict_adversarial_grid():
    # Adversarial 3x3 rank-2 Hermitian PSD matrices over Z[i] never exceed 1
    vectors = [
        [(1, 0), (0, 1), (-1, -1)],
        [(2, 1), (-1, 3), (0, -2)],
        [(3, 0), (-2, 2), (-1, -3)],
        [(0, 0), (5, 0), (-5, 1)],
    ]
    ws = [[(1, 0), (-1, 0), (0, 0)], [(1, 1), (-1, 2), (0, -3)], [(2, -1), (1, 2), (-3, -1)]]
    for z in vectors:
        uv = [((1, 0), zi) for zi in z]
        p, F = V.rank2_esp_per_and_F(uv)
        for w in ws:
            assert V.rayleigh_quad_gauss(F, w) <= p * sum(V.gnorm2(x) for x in w)


def test_27_circulant_cert06_all_dimensions():
    c6 = json.loads((CERT_DIR / "cert06_circulant_exact_fourier_spectrum.json").read_text(encoding="utf-8"))
    assert len(c6["dimensions"]) == 10
    for row in c6["dimensions"]:
        n = row["n"]
        assert row["peak_ratio_r1"] == V.frac_str(n, 2 * (n - 1))
        assert row["amgm_all_r_certified"] is True
        for mrow in row["modes"]:
            assert Fraction(mrow["ratio"]) < Fraction(1, 1)


def test_28_circulant_exact_4th_roots_over_Z_i():
    # n = 4 roots of unity {1, i, -1, -i} lie INSIDE Z[i] -> exact Gaussian integer check!
    uv = [((1, 0), (1, 0)), ((1, 0), (0, 1)), ((1, 0), (-1, 0)), ((1, 0), (0, -1))]
    p, F = V.rank2_esp_per_and_F(uv)
    assert p == 48
    # Fourier modes: f_0 = (1,1,1,1), f_1 = (1,i,-1,-i), f_2 = (1,-1,1,-1), f_3 = (1,-i,-1,i)
    f1 = [(1, 0), (0, 1), (-1, 0), (0, -1)]
    f2 = [(1, 0), (-1, 0), (1, 0), (-1, 0)]
    f3 = [(1, 0), (0, -1), (-1, 0), (0, 1)]
    assert V.rayleigh_quad_gauss(F, f1) == 32 * 4
    assert V.rayleigh_quad_gauss(F, f2) == 16 * 4
    assert V.rayleigh_quad_gauss(F, f3) == 32 * 4


def test_29_circulant_4th_roots_scaled_r2_over_Z_i():
    # n = 4 with r = 2 -> z = (2, 2i, -2, -2i), per = 24*(1 + 2^8) = 24*257 = 6168
    uv = [((1, 0), (2, 0)), ((1, 0), (0, 2)), ((1, 0), (-2, 0)), ((1, 0), (0, -2))]
    p, F = V.rank2_esp_per_and_F(uv)
    assert p == 6168
    f1 = [(1, 0), (0, 1), (-1, 0), (0, -1)]
    f2 = [(1, 0), (-1, 0), (1, 0), (-1, 0)]
    f3 = [(1, 0), (0, -1), (-1, 0), (0, 1)]
    # Exact formula: lambda_m = n^2 * (m-1)! * (n-1-m)! * r^{2m}:
    # m=1: 16*0!*2!*4 = 128; m=2: 16*1!*1!*16 = 256; m=3: 16*2!*0!*64 = 2048
    # Note f_m^* F f_m = 4 * lambda_{4-m} or 4 * lambda_m; check exact set {128, 256, 2048}
    vals = sorted([
        V.rayleigh_quad_gauss(F, f1) // 4,
        V.rayleigh_quad_gauss(F, f2) // 4,
        V.rayleigh_quad_gauss(F, f3) // 4,
    ])
    assert vals == [128, 256, 2048]
    assert max(vals) < p


def test_30_circulant_amgm_sharpness_n3_to_n10():
    # For each n in 3..10, verify (n-1) * (lambda_1/per)^n <= 1 at rational t = r^2 near (n-1)^{-1/n}
    for n in range(3, 11):
        for num in range(1, 10):
            den = 10
            num_r = n * num * V.ipow(den, n - 1)
            den_r = (n - 1) * (V.ipow(den, n) + V.ipow(num, n))
            assert (n - 1) * V.ipow(num_r, n) <= V.ipow(den_r, n)


def test_31_real_balanced_cert07_saturation():
    c7 = json.loads((CERT_DIR / "cert07_real_balanced_boundary_saturation.json").read_text(encoding="utf-8"))
    assert len(c7["family"]) == 6
    for row in c7["family"]:
        m = row["m"]
        assert row["n"] == 2 * m
        assert row["per_A"] == V.ipow(V.ipow(2, m) * V.factorial(m), 2)
        assert row["ratio"] == "1/1"


def test_32_direct_sum_two_different_blocks_exact_saturation():
    # Direct sum of 2x2 and 3x3 Hermitian PSD matrices saturates Bapat-Sunder on (3,3,-2,-2,-2)
    A = [[(0, 0) for _ in range(5)] for _ in range(5)]
    A[0][0], A[0][1], A[1][0], A[1][1] = (2, 0), (1, 1), (1, -1), (3, 0)
    A[2][2], A[2][3], A[2][4] = (2, 0), (1, 0), (0, 1)
    A[3][2], A[3][3], A[3][4] = (1, 0), (2, 0), (1, 0)
    A[4][2], A[4][3], A[4][4] = (0, -1), (1, 0), (2, 0)
    p, F = V.ryser_per_and_F(A)
    w = [(3, 0), (3, 0), (-2, 0), (-2, 0), (-2, 0)]
    assert V.rayleigh_quad_gauss(F, w) == p * sum(V.gnorm2(x) for x in w)


def test_33_real_balanced_unequal_blocks_saturation():
    # J_5 + z z^T with z = (1, 1, -1, -1, -1) = 2 J_2 + 2 J_3 also saturates at ratio 1/1
    uv = [((1, 0), (1, 0))] * 2 + [((1, 0), (-1, 0))] * 3
    p, F = V.rank2_esp_per_and_F(uv)
    w = [(3, 0), (3, 0), (-2, 0), (-2, 0), (-2, 0)]
    assert V.rayleigh_quad_gauss(F, w) == p * sum(V.gnorm2(x) for x in w)


def test_34_real_rank2_perturbed_below_one():
    # Small real perturbations of balanced z stay <= 1 on orthogonal test vectors
    uv = [((1, 0), (2, 0)), ((1, 0), (1, 0)), ((1, 0), (-1, 0)), ((1, 0), (-2, 0)),
          ((1, 0), (3, 0)), ((1, 0), (-3, 0)), ((1, 0), (1, 0)), ((1, 0), (-1, 0))]
    p, F = V.rank2_esp_per_and_F(uv)
    for w in [
        [(1, 0), (1, 0), (-1, 0), (-1, 0), (1, 0), (-1, 0), (1, 0), (-1, 0)],
        [(2, 0), (1, 0), (-1, 0), (-2, 0), (3, 0), (-3, 0), (1, 0), (-1, 0)],
    ]:
        assert V.rayleigh_quad_gauss(F, w) <= p * sum(V.gnorm2(x) for x in w)


# ---------------------------------------------------------------------------
# 4. Exact Rank-2 Complex Refutations at n = 8, 9, 10 (Tests 35-56)
# ---------------------------------------------------------------------------

def test_35_cert08_n8_exact_numbers():
    c8 = json.loads((CERT_DIR / "cert08_refutation_rank2_n8_exact.json").read_text(encoding="utf-8"))
    assert c8["n"] == 8 and c8["rank"] == 2
    assert c8["per_A"] == 573191776350720
    assert c8["w_norm2"] == 97
    assert c8["wFw"] == 56248044686676480
    assert c8["exact_gap"] == 648442380656640
    assert c8["esp_matches_ryser"] is True


def test_36_cert08_n8_ratio_above_1_0116():
    c8 = json.loads((CERT_DIR / "cert08_refutation_rank2_n8_exact.json").read_text(encoding="utf-8"))
    r = Fraction(c8["rayleigh_ratio"])
    assert r > Fraction(10116, 10000)


def test_37_cert09_n9_s1_exact_numbers():
    c9 = json.loads((CERT_DIR / "cert09_refutation_rank2_n9_s1_compact.json").read_text(encoding="utf-8"))
    assert c9["n"] == 9 and c9["rank"] == 2 and c9["s"] == 1
    assert c9["per_A"] == 6088320
    assert c9["w_norm2"] == 439
    assert c9["wFw"] == 2684345472
    assert c9["exact_gap"] == 11572992
    assert c9["esp_matches_ryser"] is True


def test_38_cert09_n9_s1_ratio_above_1_0043():
    c9 = json.loads((CERT_DIR / "cert09_refutation_rank2_n9_s1_compact.json").read_text(encoding="utf-8"))
    r = Fraction(c9["rayleigh_ratio"])
    assert r > Fraction(10043, 10000)


def test_39_cert10_n9_general_strict_violation():
    c10 = json.loads((CERT_DIR / "cert10_refutation_rank2_n9_general.json").read_text(encoding="utf-8"))
    assert c10["n"] == 9 and c10["rank"] == 2
    assert c10["exact_gap"] > 0 and c10["esp_matches_ryser"] is True
    assert Fraction(c10["rayleigh_ratio"]) > Fraction(10076, 10000)


def test_40_cert11_n10_s2_high_margin():
    c11 = json.loads((CERT_DIR / "cert11_refutation_rank2_n10_s2_high_margin.json").read_text(encoding="utf-8"))
    assert c11["n"] == 10 and c11["rank"] == 2 and c11["s"] == 2
    assert c11["exact_gap"] > 0 and c11["esp_matches_ryser"] is True
    assert Fraction(c11["rayleigh_ratio"]) > Fraction(10855, 10000)


def test_41_cert12_centered_1perp_n8_strict():
    c12 = json.loads((CERT_DIR / "cert12_centered_1perp_witnesses.json").read_text(encoding="utf-8"))
    w8_row = c12["witnesses"][0]
    assert w8_row["witness"] == "n8_gen"
    assert w8_row["exact_gap"] > 0
    assert Fraction(w8_row["rayleigh_ratio_perp"]) > Fraction(10116, 10000)


def test_42_cert12_centered_1perp_n9_strict():
    c12 = json.loads((CERT_DIR / "cert12_centered_1perp_witnesses.json").read_text(encoding="utf-8"))
    w9_row = c12["witnesses"][1]
    assert w9_row["witness"] == "n9_s1"
    assert w9_row["exact_gap"] > 0
    assert Fraction(w9_row["rayleigh_ratio_perp"]) > Fraction(10043, 10000)


def test_43_cert12_centered_1perp_n10_strict():
    c12 = json.loads((CERT_DIR / "cert12_centered_1perp_witnesses.json").read_text(encoding="utf-8"))
    w10_row = c12["witnesses"][2]
    assert w10_row["witness"] == "n10_s2"
    assert w10_row["exact_gap"] > 0
    assert Fraction(w10_row["rayleigh_ratio_perp"]) > Fraction(10855, 10000)


def test_44_cert12_centering_improves_or_preserves_ratio():
    # Because F_A 1 = per(A) 1 and 1 is orthogonal to w_perp, removing the 1-component from any
    # violating vector w strictly increases (or preserves, if sum w = 0) the Rayleigh ratio!
    c8 = json.loads((CERT_DIR / "cert08_refutation_rank2_n8_exact.json").read_text(encoding="utf-8"))
    c9 = json.loads((CERT_DIR / "cert09_refutation_rank2_n9_s1_compact.json").read_text(encoding="utf-8"))
    c11 = json.loads((CERT_DIR / "cert11_refutation_rank2_n10_s2_high_margin.json").read_text(encoding="utf-8"))
    c12 = json.loads((CERT_DIR / "cert12_centered_1perp_witnesses.json").read_text(encoding="utf-8"))
    assert Fraction(c12["witnesses"][0]["rayleigh_ratio_perp"]) >= Fraction(c8["rayleigh_ratio"])
    assert Fraction(c12["witnesses"][1]["rayleigh_ratio_perp"]) >= Fraction(c9["rayleigh_ratio"])
    assert Fraction(c12["witnesses"][2]["rayleigh_ratio_perp"]) >= Fraction(c11["rayleigh_ratio"])


def test_45_cert13_phase_stripping_restores_all_4():
    c13 = json.loads((CERT_DIR / "cert13_phase_stripping_restoration.json").read_text(encoding="utf-8"))
    assert len(c13["cases"]) == 4
    for row in c13["cases"]:
        assert row["restored_leq_1"] is True
        assert Fraction(row["ratio_real_part"]) <= Fraction(1, 1)


def test_46_cert14_exact_rank2_psd_all_4():
    c14 = json.loads((CERT_DIR / "cert14_rank2_gram_psd_certification.json").read_text(encoding="utf-8"))
    assert len(c14["matrices"]) == 4
    for row in c14["matrices"]:
        assert row["exact_rank"] == 2 and row["gram_2x2_det"] > 0 and row["hermitian_psd"] is True


def test_47_cert15_symmetry_invariance_n8():
    c15 = json.loads((CERT_DIR / "cert15_symmetry_invariance_n8.json").read_text(encoding="utf-8"))
    assert c15["exact_invariance"] is True
    assert c15["per_original"] == c15["per_transformed"]
    assert c15["wFw_original"] == c15["wFw_transformed"]


def test_48_complex_conjugation_invariance_n8():
    # Conjugating (u, v, w) preserves per(A) and w^* F w identically
    uv8_c = [(V.gconj(u), V.gconj(v)) for u, v in V.UV8]
    w8_c = [V.gconj(x) for x in V.W8]
    p0, F0 = V.rank2_esp_per_and_F(V.UV8)
    p1, F1 = V.rank2_esp_per_and_F(uv8_c)
    assert p0 == p1
    assert V.rayleigh_quad_gauss(F0, V.W8) == V.rayleigh_quad_gauss(F1, w8_c)


def test_49_complex_conjugation_invariance_n9():
    uv9_c = [(V.gconj(u), V.gconj(v)) for u, v in V.UV9_S1]
    w9_c = [V.gconj(x) for x in V.W9_S1]
    p0, F0 = V.rank2_esp_per_and_F(V.UV9_S1)
    p1, F1 = V.rank2_esp_per_and_F(uv9_c)
    assert p0 == p1
    assert V.rayleigh_quad_gauss(F0, V.W9_S1) == V.rayleigh_quad_gauss(F1, w9_c)


def test_50_scalar_homogeneity_n9():
    # Scaling (u, v) -> (2u, 2v) scales A by 4, per(A) by 4^9, and F_A by 4^9
    uv9_2 = [((2 * u[0], 2 * u[1]), (2 * v[0], 2 * v[1])) for u, v in V.UV9_S1]
    p0, F0 = V.rank2_esp_per_and_F(V.UV9_S1)
    p2, F2 = V.rank2_esp_per_and_F(uv9_2)
    scale = V.ipow(4, 9)
    assert p2 == scale * p0
    assert V.rayleigh_quad_gauss(F2, V.W9_S1) == scale * V.rayleigh_quad_gauss(F0, V.W9_S1)


def test_51_n9_s1_has_two_zero_z_coordinates():
    # Confirm z_9 has compact support (two exact zeros at indices 3 and 5)
    zs = [v for _, v in V.UV9_S1]
    zeros = [i for i, z in enumerate(zs) if z == (0, 0)]
    assert zeros == [3, 5]


def test_52_n8_all_diagonal_entries_strictly_positive():
    A8 = V.build_rank2_matrix(V.UV8)
    for i in range(8):
        assert A8[i][i][1] == 0 and A8[i][i][0] > 0


def test_53_n9_s1_diagonal_entries_ge_1():
    A9 = V.build_rank2_matrix(V.UV9_S1)
    for i in range(9):
        assert A9[i][i][1] == 0 and A9[i][i][0] >= 1


def test_54_n10_s2_diagonal_entries_ge_4():
    A10 = V.build_rank2_matrix(V.UV10_S2)
    for i in range(10):
        assert A10[i][i][1] == 0 and A10[i][i][0] >= 4


def test_55_imaginary_part_only_restoration_n9():
    # Setting real parts of z_9 to 0 leaves purely imaginary z_9 -> A_9 = J_9 + y y^T is REAL PSD!
    uv9_im = [((1, 0), (0, v[1])) for _, v in V.UV9_S1]
    p_im, F_im = V.rank2_esp_per_and_F(uv9_im)
    q_im = V.rayleigh_quad_gauss(F_im, V.W9_S1)
    wn = sum(V.gnorm2(x) for x in V.W9_S1)
    assert q_im <= p_im * wn


def test_56_master_summary_cert16_matches_witnesses():
    c16 = json.loads((CERT_DIR / "cert16_master_summary_bapat_sunder.json").read_text(encoding="utf-8"))
    assert len(c16["refutations"]) == 4
    assert [r["n"] for r in c16["refutations"]] == [8, 9, 9, 10]
    for r in c16["refutations"]:
        assert r["rank"] == 2 and r["exact_gap"] > 0 and Fraction(r["rayleigh_ratio"]) > Fraction(1, 1)
