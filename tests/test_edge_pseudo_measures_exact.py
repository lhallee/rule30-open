"""Tests for computations/edge_pseudo_measures_exact.py: the exact arithmetic against floats, the range-1 bounds
against the floating-point linear program of edge_pseudo_measures.py, and the certificates against corrupted copies."""

from __future__ import annotations

import random

from fractions import Fraction

import pytest

from computations.edge_pseudo_measures import left_edge_bound, successive_ratios, verify_pseudo_measure
from computations.edge_pseudo_measures_exact import (
    K1_FORWARD, M1, Q5, R, SQRT5, TAIL_RATIO, check_k1_lower, check_k1_upper, check_pseudo_measure,
    check_tail_ratio, infinite_k1_law, polynomial_text,
)


def test_arithmetic_and_order_agree_with_floats():
    rng = random.Random(30)
    for _ in range(300):
        x = Q5(Fraction(rng.randint(-60, 60), rng.randint(1, 9)), Fraction(rng.randint(-30, 30), rng.randint(1, 9)))
        y = Q5(Fraction(rng.randint(-60, 60), rng.randint(1, 9)), Fraction(rng.randint(-30, 30), rng.randint(1, 9)))
        fx, fy = float(x), float(y)
        assert abs(float(x * y) - fx * fy) < 1e-9 * (1 + abs(fx * fy))
        assert (x < y) == (fx < fy) or abs(fx - fy) < 1e-12
        if y:
            assert abs(float(x / y) * fy - fx) < 1e-6 * (1 + abs(fx))
    assert R * R + R == 1 and abs(float(R) - (5 ** 0.5 - 1) / 2) < 1e-15
    assert M1 == 4 - R / 8 and abs(float(M1) - (65 - 5 ** 0.5) / 16) < 1e-15


def test_range_one_bounds_hold_the_linear_program():
    masses = check_k1_upper(40)
    lower = check_k1_lower((26, 30))
    for J in (26, 30):
        lp = left_edge_bound(J, 1, 1)
        assert float(lower[J]) - 1e-9 <= lp <= float(masses[J]) + 1e-9
    assert all(left_edge_bound(J, 1, 1) <= float(masses[J]) + 1e-9 for J in (12, 16, 20))
    assert float(lower[30]) > 3.865 and float(M1 - masses[30]) < 2e-5


def test_the_checks_reject_corrupted_certificates():
    mu = [infinite_k1_law(d) for d in range(16)]
    assert check_pseudo_measure(mu, 1) and verify_pseudo_measure(mu, 1)
    bad = [list(law) for law in mu]
    bad[13][0], bad[13][4] = bad[13][0] - Fraction(1, 1000), bad[13][4] + Fraction(1, 1000)  # 000 to 100
    assert not check_pseudo_measure(bad, 1) and not verify_pseudo_measure(bad, 1)
    head = K1_FORWARD["head"]
    saved = head[5]["c"]
    head[5]["c"] = ("2",)  # promise more than the potentials give
    try:
        with pytest.raises(AssertionError):
            check_k1_lower((26,))
    finally:
        head[5]["c"] = saved


def test_tail_ratios():
    a, b = check_tail_ratio(1)
    assert a < (SQRT5 - 1) / 2 < b
    assert all(abs(ratio - float(a)) < 1e-8 for ratio in successive_ratios(48, 1, range(12, 15)))
    a2, b2 = check_tail_ratio(2)
    assert 0.7795 < float(a2) <= float(b2) < 0.7796 and b2 - a2 <= Fraction(1, 2 ** 300)
    assert polynomial_text(TAIL_RATIO[2]["f"]) == "x^5 - x^4 + x^3 + x^2 - 1"
    assert polynomial_text(TAIL_RATIO[1]["f"]) == "x^2 + x - 1"
