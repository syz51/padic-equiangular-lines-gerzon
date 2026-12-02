"""Independent 60-digit FLINT/Arb and exact SymPy verification suite.

Independently cross-checks all numerical examples, exact Hensel lifts, finite-field
ranks, harmonic polynomial quotient dimensions, and Krishna Definition 2.3 / Theorem 2.12
comparison checks accompanying:

  Yizhe Sun, "A Three-Regime Trichotomy for p-Adic Equiangular Lines and a
  Universal Harmonic Gerzon Bound" (2026).

Note: All theorems in the manuscript are proved end-to-end in Lean 4 (zero sorry,
standard axioms only, verified across 5 independent kernels in 3 languages); this
script provides independent high-precision FLINT/Arb and exact SymPy cross-checks
of concrete realizations, benchmark tables, and boundary examples.
"""

from __future__ import annotations

from fractions import Fraction
import math
import sys

import flint
import sympy as sp


def is_prime(n: int) -> bool:
    return sp.isprime(n)


def padic_val_int(n: int, p: int) -> int:
    if n == 0:
        raise ValueError("v_p(0) is +infinity")
    n = abs(int(n))
    v = 0
    while n % p == 0:
        n //= p
        v += 1
    return v


def hensel_sqrt_mod_pk(a: int, p: int, k: int) -> int:
    """Compute r in [0, p^k) with r^2 = a (mod p^k) via exact Hensel lifting."""
    a = int(a)
    if p == 2:
        assert a % 8 == 1, f"Need a = 1 (mod 8) for 2-adic square root, got {a}"
        r = 1
        target = 1 << k
        while (r * r - a) % target != 0:
            diff = (r * r - a) % target
            v = padic_val_int(diff, 2)
            r = (r + (1 << (v - 1))) % target
        return r % target
    assert a % p != 0
    r = next(c for c in range(1, p) if (c * c - a) % p == 0)
    prec = 1
    while prec < k:
        next_prec = min(2 * prec, k)
        mod = p ** next_prec
        inv_2r = pow((2 * r) % mod, -1, mod)
        r = (r - (r * r - a) * inv_2r) % mod
        prec = next_prec
    return r % (p ** k)


def rank_mod_p(matrix: list[list[int]], p: int) -> int:
    """Exact rank over F_p via SymPy finite-field DomainMatrix."""
    gf = sp.GF(p)
    dm = sp.Matrix([[int(v) % p for v in row] for row in matrix]).to_DM().convert_to(gf)
    return int(dm.rank())


def harmonic_dim(d: int, p: int) -> int:
    if p == 2:
        return d
    return math.comb(d + p - 2, p - 1) - math.comb(d + p - 4, p - 3)


def sharp_mod_p_bound(d: int, p: int) -> int:
    D = harmonic_dim(d, p)
    return D + 1 if (D % p == 0) else D


def verify_regime_1() -> None:
    print("[1/5] Verifying Regime I (gamma < 1): mod-p determinant & Hensel equicorrelated sharpness...")
    cases = [(2, 4, 3), (3, 5, 1), (5, 4, 2), (7, 6, 1)]
    prec = 20
    for p, d, m in cases:
        mod = p ** prec
        c = p ** m
        # 2-parameter Hensel equicorrelated realization tau_i = a e_i + b 1
        a = hensel_sqrt_mod_pk((1 - c) % mod, p, prec)
        # Solve d*b^2 + 2*a*b - p^m = 0 mod p^prec via Hensel iteration from b = 0
        b = 0
        cur_p = m
        while cur_p < prec:
            next_p = min(2 * cur_p if p != 2 else cur_p + 1, prec)
            mcur = p ** next_p
            fb = (d * b * b + 2 * a * b - c) % mcur
            dfb = (2 * d * b + 2 * a) % mcur
            if p == 2:
                # 2-adic step: dfb = 2 * unit, fb = 2^v * ...
                if fb != 0:
                    v = padic_val_int(fb, 2)
                    b = (b + (1 << (v - 1))) % mcur
            else:
                b = (b - fb * pow(dfb, -1, mcur)) % mcur
            cur_p = next_p
        # Verify exact Gram entries mod p^prec
        G_mod_p = []
        for i in range(d):
            row = []
            for j in range(d):
                val = ((a + b) ** 2 + (d - 1) * b * b) % mod if i == j else (2 * a * b + d * b * b) % mod
                expected = 1 if i == j else c
                assert (val - expected) % mod == 0, f"Regime I Gram mismatch at (p={p}, d={d}, m={m})"
                row.append(val % p)
            G_mod_p.append(row)
        assert rank_mod_p(G_mod_p, p) == d
        print(f"    OK: (p={p}, d={d}, gamma={p}^(-{m})): exact Gram mod {p}^{prec}, rank_{{F_{p}}}(G) = {d}")


def verify_regime_2() -> None:
    print("[2/5] Verifying Regime II (gamma = 1): rational circle, 60-digit FLINT discriminant & Def. 2.3...")
    # 1. Exact symbolic identity of rationalCircle in SymPy
    u, v = sp.symbols("u v")
    x1, y1 = (1 - u ** 2) / (1 + u ** 2), 2 * u / (1 + u ** 2)
    x2, y2 = (1 - v ** 2) / (1 + v ** 2), 2 * v / (1 + v ** 2)
    assert sp.simplify(x1 ** 2 + y1 ** 2 - 1) == 0
    ip_num = sp.expand(sp.together(x1 * x2 + y1 * y2) * (1 + u ** 2) * (1 + v ** 2))
    assert sp.expand(ip_num - (1 - u ** 2 - v ** 2 + u ** 2 * v ** 2 + 4 * u * v)) == 0

    # 2. Exact Def.-2.3 compliance checks via exact rationals / p-adic valuation
    def check_rational_circle_def23(p: int, d: int, t_vals: list[int], expect_cs: bool) -> None:
        vecs = [
            (Fraction(1 - (p * t) ** 2, 1 + (p * t) ** 2), Fraction(2 * p * t, 1 + (p * t) ** 2))
            for t in t_vals
        ]
        n = len(vecs)
        for i in range(n):
            assert vecs[i][0] ** 2 + vecs[i][1] ** 2 == 1
            for j in range(i + 1, n):
                ip = vecs[i][0] * vecs[j][0] + vecs[i][1] * vecs[j][1]
                assert ip.numerator % p != 0 and ip.denominator % p != 0
                assert vecs[i] != vecs[j] and (vecs[i][0] != -vecs[j][0] or vecs[i][1] != -vecs[j][1])
        A = sum(x * x for x, _ in vecs)
        B = sum(x * y for x, y in vecs)
        C = sum(y * y for _, y in vecs)
        assert A + C == n
        delta = (A - C) ** 2 + 4 * B * B
        tr_s2 = (A + C) ** 2 - 2 * (A * C - B * B)
        # Check Q_p squareness of delta
        vd = padic_val_int(delta.numerator, p) - padic_val_int(delta.denominator, p)
        assert vd % 2 == 0
        num_u = delta.numerator // (p ** padic_val_int(delta.numerator, p))
        den_u = delta.denominator // (p ** padic_val_int(delta.denominator, p))
        if p == 2:
            unit_mod = (num_u * pow(den_u, -1, 8)) % 8
            assert unit_mod == 1
        else:
            unit_mod = (num_u * pow(den_u, -1, p)) % p
            assert pow(unit_mod, (p - 1) // 2, p) == 1
        # Check Krishna Cond. (iii) Cauchy-Schwarz: 2*v_p(n) >= v_p(d) + v_p(Tr(S^2))
        v_n = padic_val_int(n, p)
        v_d = padic_val_int(d, p)
        v_tr2 = padic_val_int(tr_s2.numerator, p) - padic_val_int(tr_s2.denominator, p)
        cs_holds = (2 * v_n) >= (v_d + v_tr2)
        assert cs_holds == expect_cs
        print(
            f"    OK: Q_{p}^{d}, n={n}: exact rational circle, v_{p}(Delta)={vd} (Q_{p} square), "
            f"v_{p}(Tr S^2)={v_tr2}, Cond(iii) CS={cs_holds}"
        )

    check_rational_circle_def23(5, 2, list(range(24)), True)
    check_rational_circle_def23(3, 2, list(range(10)), True)
    check_rational_circle_def23(2, 2, [2 * j for j in range(5)], False)   # Krishna Thm 2.4 parity obstruction!
    check_rational_circle_def23(2, 3, [2 * j for j in range(5)], True)    # Full Def. 2.3 in Q_2^3!
    check_rational_circle_def23(2, 2, [2] + [4 * j for j in range(1, 64)], True)  # Full Def. 2.3 in Q_2^2!

    # 2b. Hensel-lifted (sqrt(1 - (4u_j)^2), 4u_j) witness at n = 32 in Q_2^2 (Remark 3.5)
    prec2 = 40
    mod2 = 1 << prec2
    u_vals_32 = [1] + [4 * j for j in range(1, 32)]
    vecs_32 = [
        (hensel_sqrt_mod_pk((1 - (4 * u) ** 2) % mod2, 2, prec2), (4 * u) % mod2)
        for u in u_vals_32
    ]
    for i in range(32):
        assert (vecs_32[i][0] ** 2 + vecs_32[i][1] ** 2 - 1) % mod2 == 0
        for j in range(i + 1, 32):
            ip_ij = (vecs_32[i][0] * vecs_32[j][0] + vecs_32[i][1] * vecs_32[j][1]) % mod2
            assert ip_ij % 2 == 1
            assert (vecs_32[i][0] - vecs_32[j][0]) % mod2 != 0 or (vecs_32[i][1] - vecs_32[j][1]) % mod2 != 0
            assert (vecs_32[i][0] + vecs_32[j][0]) % mod2 != 0 or (vecs_32[i][1] + vecs_32[j][1]) % mod2 != 0
    A32 = sum(x * x for x, _ in vecs_32) % mod2
    B32 = sum(x * y for x, y in vecs_32) % mod2
    C32 = sum(y * y for _, y in vecs_32) % mod2
    delta32 = ((A32 - C32) ** 2 + 4 * B32 * B32) % mod2
    tr2_32 = (32 * 32 - 2 * (A32 * C32 - B32 * B32)) % mod2
    vd32 = padic_val_int(delta32, 2)
    assert vd32 % 2 == 0 and ((delta32 >> vd32) % 8 == 1)
    vtr2_32 = padic_val_int(tr2_32, 2)
    assert (2 * padic_val_int(32, 2)) >= (1 + vtr2_32)
    print(
        f"    OK: Q_2^2, n=32 (Hensel-lifted, mod 2^{prec2}): v_2(Delta)={vd32} (Q_2 square), "
        f"v_2(Tr S^2)={vtr2_32}, Cond(iii) CS=True"
    )

    # 3. 60-digit FLINT/Arb cross-check of archimedean vs exact rational discriminant Delta at p=2, n=8
    flint.ctx.dps = 60
    vecs_q = [
        (Fraction(1 - (2 * t) ** 2, 1 + (2 * t) ** 2), Fraction(4 * t, 1 + (2 * t) ** 2))
        for t in range(1, 9)
    ]
    Aq = sum(x * x for x, _ in vecs_q)
    Bq = sum(x * y for x, y in vecs_q)
    Cq = sum(y * y for _, y in vecs_q)
    Delta_q = (Aq - Cq) ** 2 + 4 * Bq * Bq
    Delta_exact_arb = flint.arb(Delta_q.numerator) / flint.arb(Delta_q.denominator)
    Ab, Bb, Cb = flint.arb(0), flint.arb(0), flint.arb(0)
    for t in range(1, 9):
        den = flint.arb(1 + (2 * t) ** 2)
        xt = flint.arb(1 - (2 * t) ** 2) / den
        yt = flint.arb(4 * t) / den
        Ab += xt * xt
        Bb += xt * yt
        Cb += yt * yt
    Delta_arb = (Ab - Cb) ** 2 + flint.arb(4) * (Bb ** 2)
    assert abs(Delta_arb - Delta_exact_arb) < flint.arb("1e-55")
    print(f"    OK: 60-digit FLINT/Arb discriminant agreement (< 1e-55) on rationalCircle(2, 1..8)")


def verify_regime_3_bounds_and_ranks() -> None:
    print("[3/5] Verifying Regime III (gamma > 1): F_p-rank of J_n - I_n & harmonic Gerzon table...")
    for p in (2, 3, 5, 7, 11):
        for n in range(1, 20):
            M = [[0 if i == j else 1 for j in range(n)] for i in range(n)]
            rk = rank_mod_p(M, p)
            exp = n - 1 if ((n - 1) % p == 0) else n
            assert rk == exp, f"Rank mismatch for J_{n}-I_{n} mod {p}: got {rk}, exp {exp}"
    for p in (2, 3, 5, 7):
        row = []
        for d in (1, 2, 3, 4, 5, 6):
            D = harmonic_dim(d, p)
            U = D + 1
            S = sharp_mod_p_bound(d, p)
            if p == 3:
                assert U == d * (d + 1) // 2
            if p >= 3 and d == 2:
                assert D == 2 and S == 2
            row.append(f"d={d}:(D={D},S={S})")
        print(f"    p={p}: " + ", ".join(row))


def verify_regime_3_conic_all_odd_primes() -> None:
    print("[4/5] Verifying exact d=3 conic maximum n = p + 1 for odd primes p = 3, 5, 7, 11, 13...")
    # Symbolic verification of the universal stereographic conic identity in SymPy
    a, b, u1, w1, u2, w2 = sp.symbols("a b u1 w1 u2 w2")
    def V(u, w):
        return ((w ** 2 - u ** 2) * a - 2 * u * w * b, (u ** 2 - w ** 2) * b - 2 * u * w * a, u ** 2 + w ** 2)
    V1, V2 = V(u1, w1), V(u2, w2)
    d11 = sp.expand(sum(x * x for x in V1)).subs(a ** 2, -1 - b ** 2)
    d12 = sp.expand(sum(x * y for x, y in zip(V1, V2))).subs(a ** 2, -1 - b ** 2)
    assert sp.expand(d11) == 0
    assert sp.expand(d12 - 2 * (u1 * w2 - u2 * w1) ** 2) == 0

    prec = 15
    for p in (3, 5, 7, 11, 13):
        mod = p ** prec
        # Find (a0, b0) in F_p with a0^2 + b0^2 + 1 = 0 mod p
        a0, b0 = next(
            (x, y) for x in range(p) for y in range(p) if (x * x + y * y + 1) % p == 0
        )
        pts = [(1, t) for t in range(p)] + [(0, 1)]
        lifted = []
        for u_i, w_i in pts:
            vx = (w_i * w_i - u_i * u_i) * a0 - 2 * u_i * w_i * b0
            vy = (u_i * u_i - w_i * w_i) * b0 - 2 * u_i * w_i * a0
            vz = u_i * u_i + w_i * w_i
            coords = [vx % mod, vy % mod, vz % mod]
            idx = next(k for k in range(3) if coords[k] % p != 0)
            other_sq = sum(coords[k] ** 2 for k in range(3) if k != idx)
            target_sq = (p * p - other_sq) % mod
            u_lift = hensel_sqrt_mod_pk(target_sq, p, prec)
            if (u_lift - coords[idx]) % p != 0:
                u_lift = (-u_lift) % mod
            assert (u_lift - coords[idx]) % p == 0
            coords[idx] = u_lift
            lifted.append(tuple(coords))
        assert len(lifted) == p + 1
        off_sq = set()
        for i in range(p + 1):
            norm_i = sum(c * c for c in lifted[i]) % mod
            assert (norm_i - p * p) % mod == 0
            for j in range(i + 1, p + 1):
                dot_ij = sum(lifted[i][k] * lifted[j][k] for k in range(3)) % mod
                assert dot_ij % p != 0
                off_sq.add((dot_ij * dot_ij) % mod)
        print(
            f"    OK: Q_{p}^3, n={p+1}, gamma={p}^2: exact Hensel conic lift mod {p}^{prec}, "
            f"{len(off_sq)} distinct off-diag squares"
        )


def verify_explicit_witnesses() -> None:
    print("[5/5] Verifying explicit Q_3^3 (n=4) and Q_5^3 (n=6) witnesses bypassing Krishna Thm. 2.12...")
    prec = 30
    for p, rad, make_vecs in [
        (3, 7, lambda s, mod: [(1, 1, s), (1, 1, (-s) % mod), (1, (-1) % mod, s), (1, (-1) % mod, (-s) % mod)]),
        (5, 24, lambda s, mod: [(0, 1, s), (0, 1, (-s) % mod), (1, 0, s), (1, 0, (-s) % mod), (1, s, 0), (1, (-s) % mod, 0)]),
    ]:
        mod = p ** prec
        s = hensel_sqrt_mod_pk(rad, p, prec)
        vecs = make_vecs(s, mod)
        n = len(vecs)
        off_sq = set()
        H = [[0] * n for _ in range(n)]
        for i in range(n):
            for j in range(n):
                dot = sum(vecs[i][k] * vecs[j][k] for k in range(3)) % mod
                H[i][j] = pow(dot % p, p - 1, p)
                if i == j:
                    assert (dot - p * p) % mod == 0
                else:
                    assert dot % p != 0
                    off_sq.add((dot * dot) % mod)
        assert H == [[0 if i == j else 1 for j in range(n)] for i in range(n)]
        rk = rank_mod_p(H, p)
        assert rk == n - 1
        assert len(off_sq) > 1
        print(
            f"    OK: Q_{p}^3, n={n} (> d=3), gamma={p}^2 mod {p}^{prec}: "
            f"rank_{{F_{p}}}(H^(p-1)) = {rk}, {len(off_sq)} distinct squares (bypasses Krishna Thm. 2.12)"
        )


def main() -> None:
    verify_regime_1()
    verify_regime_2()
    verify_regime_3_bounds_and_ranks()
    verify_regime_3_conic_all_odd_primes()
    verify_explicit_witnesses()
    print("\nALL FLINT/Arb AND SYMPY CHECKS PASSED.")


if __name__ == "__main__":
    try:
        main()
    except Exception as exc:
        print(f"VERIFICATION FAILED: {exc}", file=sys.stderr)
        sys.exit(1)
