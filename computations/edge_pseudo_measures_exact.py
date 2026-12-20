"""Exact certificates for the pseudo-measure programs of `edge_pseudo_measures.py`: the supremum over J of the range-1
bound B_1(J) on the left-edge frame is (65 - sqrt 5)/16, and the least ratio at which a pseudo-measure of range
k = 1, 2, 3 can fade to white is an algebraic number rho_k (`negative-results/diagonals/edge-pseudo-measures.md`).

Upper bound.  `infinite_k1_law(d)` is an infinite range-1 pseudo-measure over Q(sqrt 5) with a tail of ratio
r = (sqrt 5 - 1)/2 from the diagonal 11 on. Its mass on diagonals 0 .. J-1 is (65 - sqrt 5)/16 - r^(J-11)/8 for
J >= 11, so B_1(J) is at most that.

Lower bound.  `K1_FORWARD` and `K1_END` are dual certificates (potentials psi_d on pairs, multipliers g_d of the
stationarity row, values c_d) over Q(sqrt 5), each a head followed by a geometric tail. Glued at the middle diagonal
they give B_1(J) >= (65 - sqrt 5)/16 - |Q| r^(ceil(J/2) - 1) - |E| r^(floor(J/2)) for J >= 26, by the junction lemma
of the entry; `check_k1_lower` checks the heads, the tail inequalities for every diagonal, and the glued certificate
with every c_d recomputed as an exact minimum over words.

Fade rates.  `TAIL_RATIO` holds, for k = 1, 2, 3, a monic integer polynomial f, a tail u > 0 of ratio rho_k (a root
of f) and weights y > 0, z with A(w) = y(w[1:]) - rho_k y(w[:-1]) + z(img w) - z(w[2:]) >= 0 on every nonwhite word
and A(0^(k+1) 1) > 0. `check_tail_ratio` isolates rho_k in a rational interval of width 2^-300 and checks the
equations in Q[x]/(f) and the signs on the interval.

    python -m computations.edge_pseudo_measures_exact      # all the checks, about 1 s
"""

from __future__ import annotations

from fractions import Fraction
from itertools import product
from math import isqrt

from computations.edge_pseudo_measures import black_mass, verify_pseudo_measure


class Q5:
    """An element a + b sqrt 5 of Q(sqrt 5), with Fractions a and b; its order is exact since sqrt 5 is irrational."""

    __slots__ = ("a", "b")

    def __init__(self, a=0, b=0):
        self.a = Fraction(a)
        self.b = Fraction(b)

    @staticmethod
    def lift(x) -> Q5:
        return x if isinstance(x, Q5) else Q5(x)

    def __add__(self, o):
        o = Q5.lift(o)
        return Q5(self.a + o.a, self.b + o.b)

    __radd__ = __add__

    def __neg__(self):
        return Q5(-self.a, -self.b)

    def __sub__(self, o):
        return self + (-Q5.lift(o))

    def __rsub__(self, o):
        return Q5.lift(o) - self

    def __mul__(self, o):
        o = Q5.lift(o)
        return Q5(self.a * o.a + 5 * self.b * o.b, self.a * o.b + self.b * o.a)

    __rmul__ = __mul__

    def inverse(self) -> Q5:
        norm = self.a * self.a - 5 * self.b * self.b  # not 0 for a nonzero element
        return Q5(self.a / norm, -self.b / norm)

    def __truediv__(self, o):
        return self * Q5.lift(o).inverse()

    def __rtruediv__(self, o):
        return Q5.lift(o) * self.inverse()

    def __pow__(self, e: int):
        out, base = Q5(1), self if e >= 0 else self.inverse()
        e = abs(e)
        while e:
            if e & 1:
                out = out * base
            base, e = base * base, e >> 1
        return out

    def sign(self) -> int:
        """The exact sign of a + b sqrt 5."""
        sa, sb = (self.a > 0) - (self.a < 0), (self.b > 0) - (self.b < 0)
        if sa == 0 or sb == 0 or sa == sb:
            return sa or sb
        return sa if self.a * self.a > 5 * self.b * self.b else sb

    def __eq__(self, o):
        o = Q5.lift(o)
        return self.a == o.a and self.b == o.b

    def __hash__(self):
        return hash((self.a, self.b))

    def __lt__(self, o):
        return (self - o).sign() < 0

    def __le__(self, o):
        return (self - o).sign() <= 0

    def __gt__(self, o):
        return (self - o).sign() > 0

    def __ge__(self, o):
        return (self - o).sign() >= 0

    def __bool__(self):
        return bool(self.a or self.b)

    def __abs__(self):
        return self if self.sign() >= 0 else -self

    def __float__(self):
        return float(self.a + self.b * Fraction(isqrt(5 << 800), 1 << 400))  # sqrt 5 to 400 bits

    def __repr__(self):
        return str(self.a) if not self.b else f"({self.a} {'+' if self.b > 0 else '-'} {abs(self.b)} sqrt5)"


SQRT5 = Q5(0, 1)
R = (SQRT5 - 1) / 2  # r^2 + r = 1
M1 = (65 - SQRT5) / 16  # the supremum of B_1(J)


def allowed_words(d: int, k: int) -> list[tuple[int, ...]]:
    """The words on positions d-2 .. d+k-1 with the positions < 0 white and the position 0 black."""
    return [w for w in product((0, 1), repeat=k + 2)
            if all(w[j] == (1 if d - 2 + j == 0 else 0) for j in range(k + 2) if d - 2 + j <= 0)]


def image(w: tuple[int, ...]) -> tuple[int, ...]:
    """R'[d .. d+k-1] for the word w on positions d-2 .. d+k-1."""
    return tuple(w[j - 2] ^ (w[j - 1] | w[j]) for j in range(2, len(w)))


def check_pseudo_measure(mu: list, k: int) -> bool:
    """An exact check, written apart from `verify_pseudo_measure`, of the boundary, normalization, nonnegativity,
    stationarity and shift conditions of a range-k pseudo-measure (laws in `itertools.product` order)."""
    W = list(product((0, 1), repeat=k + 2))
    for d, law in enumerate(mu):
        if len(law) != len(W) or any(v < 0 for v in law) or sum(law, Q5(0)) != 1:
            return False
        ok = set(allowed_words(d, k))
        if any(v and w not in ok for v, w in zip(law, W)):
            return False
        net: dict = {}
        for v, w in zip(law, W):
            if v:
                net[image(w)] = net.get(image(w), 0) + v
                net[w[2:]] = net.get(w[2:], 0) - v
        if any(net.values()):
            return False
    for d in range(len(mu) - 1):
        net = {}
        for v, w in zip(mu[d], W):
            if v:
                net[w[1:]] = net.get(w[1:], 0) + v
        for v, w in zip(mu[d + 1], W):
            if v:
                net[w[:-1]] = net.get(w[:-1], 0) - v
        if any(net.values()):
            return False
    return True


def dual_bound(k: int, J: int, psi: dict, phi: dict) -> tuple:
    """The lower bound sum_d c_d on B_k(J) from potentials psi[(d, m)] on (k+1)-words and phi[(d, m)] on k-words
    (missing entries 0), with c_d recomputed as the minimum over the allowed words w at d of
    [w_2 = 1] - psi_d(w[1:]) + psi_{d-1}(w[:-1]) - phi_d(img w) + phi_d(w[2:]) and psi_{-1} = psi_{J-1} = 0.
    Weak duality: multiply by mu_d[w] and sum; the phi terms vanish by stationarity, the psi terms telescope."""
    cs = []
    for d in range(J):
        values = []
        for w in allowed_words(d, k):
            v = Q5(w[2]) - phi.get((d, image(w)), 0) + phi.get((d, w[2:]), 0)
            if d <= J - 2:
                v = v - psi.get((d, w[1:]), 0)
            if d >= 1:
                v = v + psi.get((d - 1, w[:-1]), 0)
            values.append(v)
        cs.append(min(values))
    return sum(cs, Q5(0)), cs


# --- range 1: the upper bound -------------------------------------------------------------------------------------

def infinite_k1_law(d: int) -> list[Q5]:
    """The law at diagonal d of the infinite range-1 pseudo-measure, on the words R_{d-2} R_{d-1} R_d in
    `itertools.product` order. From d = 11 on it is 000: 1 - 2a - b, 100: a, 110: b, 111: a with a = r^(d-9)/8,
    b = r a, and the shift and stationarity rows reduce to r + r^2 = 1."""
    t = R * R / 16
    half, quarter = Fraction(1, 2), Fraction(1, 4)
    head = {
        0: {"001": 1},
        1: {"011": 1},
        2: {"110": 1},
        3: {"100": half, "101": half},
        4: {"000": half - t, "001": t, "011": half},
        5: {"000": half - t, "011": t, "110": half},
        6: {"000": half - t, "100": quarter, "101": quarter, "110": t},
        7: {"000": 3 * quarter - t, "010": t, "011": quarter - t, "101": t},
        8: {"000": 3 * quarter - t, "010": t, "100": t, "110": quarter - 3 * t, "111": 2 * t},
        9: {"000": 3 * quarter, "100": Fraction(1, 8), "101": R / 8, "111": R * R / 8},
        10: {"000": Fraction(7, 8), "011": R / 8, "110": R * R / 8},
    }
    if d in head:
        law = head[d]
    else:
        a = R ** (d - 9) / 8
        law = {"000": 1 - 2 * a - R * a, "100": a, "110": R * a, "111": a}
    out = [Q5(0)] * 8
    for word, v in law.items():
        out[int(word, 2)] = Q5.lift(v)
    return out


def check_k1_upper(D: int) -> list[Q5]:
    """Check the first D laws of the infinite range-1 pseudo-measure with both exact checkers and the tail identities;
    return its masses on diagonals 0 .. J-1 for J = 0 .. D."""
    mu = [infinite_k1_law(d) for d in range(D)]
    assert check_pseudo_measure(mu, 1) and verify_pseudo_measure(mu, 1)
    a = lambda d: R ** (d - 9) / 8
    assert R + R * R == 1 and all(a(d + 1) == R * a(d) and a(d + 1) + R * a(d + 1) == a(d) for d in (11, 12))
    masses = [Q5(0)]
    for law in mu:
        masses.append(masses[-1] + law[1] + law[3] + law[5] + law[7])  # the words ending in a black R_d
    assert black_mass(mu, 1) == masses[D]
    assert all(masses[J] == M1 - R ** (J - 11) / 8 for J in range(11, D + 1))
    return masses


# --- range 1: the lower bound -------------------------------------------------------------------------------------

def _q(v: tuple) -> Q5:
    return Q5(Fraction(v[0]), Fraction(v[1]) if len(v) > 1 else 0)


# The forward certificate: an explicit head on the diagonals d < 12, then psi_d = P + (-r)^d Q, g_d = -1 + (-r)^d h
# and c_d = 0, with P the indicator of the pair 00. Its values sum to M1 - 1.
K1_FORWARD = {
    "head": [
        {"psi": {"00": ("0",), "01": ("0",), "10": ("0",), "11": ("0",)}, "g": ("0",), "c": ("1",)},
        {"psi": {"00": ("0",), "01": ("0",), "10": ("-133/16", "5/16"), "11": ("-283/16", "11/16")},
         "g": ("-83/8", "3/8"), "c": ("299/16", "-11/16")},
        {"psi": {"00": ("-125/8", "5/8"), "01": ("0",), "10": ("-283/16", "11/16"), "11": ("-75/8", "3/8")},
         "g": ("117/16", "-5/16"), "c": ("0",)},
        {"psi": {"00": ("-125/8", "5/8"), "01": ("-75/4", "3/4"), "10": ("-75/8", "3/8"), "11": ("-25/2", "1/2")},
         "g": ("-33/16", "1/16"), "c": ("0",)},
        {"psi": {"00": ("0",), "01": ("1",), "10": ("25/8", "-1/8"), "11": ("-17/8", "1/8")},
         "g": ("-25/4", "1/4"), "c": ("-125/8", "5/8")},
        {"psi": {"00": ("-1",), "01": ("0",), "10": ("-25/8", "1/8"), "11": ("1",)}, "g": ("25/8", "-1/8"),
         "c": ("1",)},
        {"psi": {"00": ("13/4", "-1/4"), "01": ("0",), "10": ("21/4", "-1/4"), "11": ("33/8", "-1/8")},
         "g": ("-17/8", "1/8"), "c": ("-17/4", "1/4")},
        {"psi": {"00": ("9/4", "-1/4"), "01": ("1",), "10": ("13/4", "-1/4"), "11": ("0",)}, "g": ("-17/4", "1/4"),
         "c": ("1",)},
        {"psi": {"00": ("9/4", "-1/4"), "01": ("-1/4", "1/4"), "10": ("0",), "11": ("2",)}, "g": ("1",),
         "c": ("0",)},
        {"psi": {"00": ("9/4", "-1/4"), "01": ("-5/4", "1/4"), "10": ("2",), "11": ("3/4", "1/4")},
         "g": ("-9/4", "1/4"), "c": ("0",)},
        {"psi": {"00": ("4", "-1"), "01": ("0",), "10": ("5/2", "-1/2"), "11": ("3/2", "-1/2")}, "g": ("-2",),
         "c": ("-7/4", "3/4")},
        {"psi": {"00": ("1",), "01": ("-1", "1"), "10": ("-3/2", "1/2"), "11": ("-2", "1")}, "g": ("-3/2", "1/2"),
         "c": ("3", "-1")},
    ],
    "Q": {"00": ("0",), "01": ("-123", "-55"), "10": ("38", "17"), "11": ("-47/2", "-21/2")},
    "h": ("-123/2", "-55/2"),
}
# The end layer, indexed by i = J - 1 - d: psi_0 = 0, an explicit head for i < 2, then psi_i = P + r^i E,
# g_i = -1 + r^i and c_i = 0. Its values sum to 1.
K1_END = {
    "head": [
        {"psi": {"00": ("0",), "01": ("0",), "10": ("0",), "11": ("0",)}, "g": ("-3/4", "1/4"), "c": ("1",)},
        {"psi": {"00": ("1",), "01": ("1/4", "1/4"), "10": ("1/4", "1/4"), "11": ("1",)}, "g": ("-1/4", "-1/4"),
         "c": ("0",)},
    ],
    "E": {"00": ("0",), "01": ("0",), "10": ("1/2", "1/2"), "11": ("3/2", "1/2")},
}
PAIRS = [(0, 0), (0, 1), (1, 0), (1, 1)]
P_00 = {(0, 0): Q5(1), (0, 1): Q5(0), (1, 0): Q5(0), (1, 1): Q5(0)}


def _pairs(table: dict) -> dict:
    return {(int(m[0]), int(m[1])): _q(v) for m, v in table.items()}


def k1_certificates():
    """The forward and end-layer certificates as functions: (psi_A, g_A, c_A, psi_B, g_B, c_B, |Q|, |E|)."""
    headA = [(_pairs(e["psi"]), _q(e["g"]), _q(e["c"])) for e in K1_FORWARD["head"]]
    headB = [(_pairs(e["psi"]), _q(e["g"]), _q(e["c"])) for e in K1_END["head"]]
    Q, h, E = _pairs(K1_FORWARD["Q"]), _q(K1_FORWARD["h"]), _pairs(K1_END["E"])
    dA, iB = len(headA), len(headB)

    def psi_A(d, m):
        return Q5(0) if d < 0 else headA[d][0][m] if d < dA else P_00[m] + (-R) ** d * Q[m]

    def g_A(d):
        return headA[d][1] if d < dA else -1 + (-R) ** d * h

    def c_A(d):
        return headA[d][2] if d < dA else Q5(0)

    def psi_B(i, m):
        return Q5(0) if i == 0 else headB[i][0][m] if i < iB else P_00[m] + R ** i * E[m]

    def g_B(i):
        return headB[i][1] if i < iB else -1 + R ** i

    def c_B(i):
        return headB[i][2] if i < iB else Q5(0)

    return psi_A, g_A, c_A, psi_B, g_B, c_B, max(map(abs, Q.values())), max(map(abs, E.values()))


def _s(w) -> int:
    """[R'_d = 1] - [R_d = 1] for the word w = R_{d-2} R_{d-1} R_d: the stationarity row of range 1."""
    return (w[0] ^ (w[1] | w[2])) - w[2]


def check_k1_lower(Js=(26, 30, 40)) -> dict:
    """Check the two range-1 dual certificates and return, for each J in Js, the exact lower bound of the glued
    certificate, which is at least M1 - |Q| r^(ceil(J/2) - 1) - |E| r^(floor(J/2))."""
    psi_A, g_A, c_A, psi_B, g_B, c_B, nQ, nE = k1_certificates()
    dA, iB = len(K1_FORWARD["head"]), len(K1_END["head"])
    W = list(product((0, 1), repeat=3))
    slack = {w: w[2] - P_00[w[1:]] + P_00[w[:2]] + _s(w) for w in W}  # the stationary pattern: P, g = -1, c = 0
    assert all(v >= 0 for v in slack.values())
    Q, h, E = _pairs(K1_FORWARD["Q"]), _q(K1_FORWARD["h"]), _pairs(K1_END["E"])
    # the forward head and 40 tail diagonals one by one
    for d in range(dA + 41):
        for w in allowed_words(d, 1):
            assert w[2] - psi_A(d, w[1:]) + psi_A(d - 1, w[:2]) - g_A(d) * _s(w) >= c_A(d), ("forward", d, w)
    # every forward diagonal d > 12: the constraint is slack(w) + (-r)^d B(w) >= 0
    for w in W:
        B = -Q[w[1:]] - Q[w[:2]] / R - h * _s(w)
        assert (B == 0) if slack[w] == 0 else slack[w] >= R ** (dA + 1) * abs(B), ("forward tail", w)
    assert sum((c_A(d) for d in range(dA)), Q5(0)) == M1 - 1
    # the end layer, the same way: the constraint at i >= 2 is slack(w) + r^i C(w) >= 0
    for i in range(iB + 41):
        for w in W:
            assert w[2] - psi_B(i, w[1:]) + psi_B(i + 1, w[:2]) - g_B(i) * _s(w) >= c_B(i), ("end", i, w)
    for w in W:
        C = -E[w[1:]] + R * E[w[:2]] - _s(w)
        assert (C >= 0) if slack[w] == 0 else slack[w] + R ** iB * min(C, Q5(0)) >= 0, ("end tail", w)
    assert sum((c_B(i) for i in range(iB)), Q5(0)) == 1
    out = {}
    for J in Js:
        j0, L = (J + 1) // 2, J // 2
        assert j0 - 1 >= dA and L >= iB
        psi, phi = {}, {}
        for d in range(J):
            if d <= J - 2:
                for m in PAIRS:
                    psi[(d, m)] = psi_A(d, m) if d < j0 else psi_B(J - 1 - d, m)
            phi[(d, (1,))] = g_A(d) if d < j0 else g_B(J - 1 - d)
        bound, _ = dual_bound(1, J, psi, phi)
        assert bound >= M1 - R ** (j0 - 1) * nQ - R ** L * nE
        out[J] = bound
    return out


# --- the least ratio of a geometric tail --------------------------------------------------------------------------

# For each k: f (coefficients from degree 0, monic), a float near its root rho_k, the tail u on the words S (field
# elements as coefficient lists in Q[x]/(f)), and the weights y on the nonzero (k+1)-words and z on the k-words.
TAIL_RATIO = {
    1: {"f": [-1, 1, 1], "rho": 0.6180339887498949, "S": ["100", "110", "111"],
        "u": [["1", "-1"], ["-1", "2"], ["1", "-1"]],
        "y": {"01": ["10"], "10": ["0", "10"], "11": ["10"]}, "z": {"0": [], "1": ["10", "-10"]}},
    2: {"f": [-1, 0, 1, 1, -1, 1], "rho": 0.779544663820935,
        "S": ["0010", "0100", "1000", "1001", "1010", "1101", "1110", "1111"],
        "u": [["5/9", "-11/9", "4/3", "-8/9", "1/9"], ["-7/9", "10/9", "1/3", "-5/9", "4/9"], ["1", "-1"],
              ["1/9", "5/9", "-4/3", "11/9", "-7/9"], ["-1/9", "4/9", "-2/3", "7/9", "-2/9"],
              ["-2/9", "-1/9", "2/3", "-4/9", "5/9"], ["5/9", "-2/9", "-2/3", "1/9", "1/9"],
              ["-1/9", "4/9", "1/3", "-2/9", "-2/9"]],
        "y": {"001": ["0", "-20/3", "100/3", "-80/3", "40/3"], "010": ["10"], "011": ["10"],
              "100": ["-50/3", "80/3", "20/3", "-40/3", "40/3"], "101": ["10"],
              "110": ["20/3", "-20/3", "40/3", "-20/3", "20/3"], "111": ["10", "-20/3", "-20/3", "40/3", "-20/3"]},
        "z": {"00": [], "01": ["10/3", "-20/3", "40/3", "-20/3"], "10": ["40/3", "-50/3", "40/3", "-20/3"],
              "11": ["50/3", "-50/3", "-20/3", "40/3", "-40/3"]}},
    3: {"f": [-1, 0, 0, 1, 1], "rho": 0.8191725133961645,
        "S": ["00100", "01000", "01001", "10000", "10010", "11000", "11100", "11110", "11111"],
        "u": [["2", "0", "-2", "-1"], ["1", "-1", "-1", "1"], ["-1", "-1", "2", "1"], ["1", "-1"],
              ["-1", "2", "0", "-1"], ["-1", "2", "0", "-1"], ["-1", "-1", "2", "1"], ["1", "-1", "-1", "1"],
              ["0", "1", "0", "-1"]],
        "y": {"0001": ["10"], "0010": ["20", "-20", "-10", "20"], "0011": ["10"], "0100": ["10"], "0101": ["10"],
              "0110": ["0", "10"], "0111": ["0", "60", "-20", "-50"], "1000": ["20", "20", "-20", "-30"],
              "1001": ["30", "-30", "-10", "20"], "1010": ["10"], "1011": ["10"], "1100": ["10"], "1101": ["10"],
              "1110": ["-20", "-30", "40", "50"], "1111": ["-20", "20", "20"]},
        "z": {"000": [], "001": ["10", "0", "-10"], "010": ["-20", "-10", "20", "30"], "011": ["-30", "10", "30", "10"],
              "100": ["-30", "20", "20", "10"], "101": ["-40", "20", "30", "10"], "110": ["-20", "-10", "20", "30"],
              "111": ["-20", "40", "0", "-20"]}},
}


def _trim(p: list) -> list:
    p = list(p)
    while p and p[-1] == 0:
        p.pop()
    return p


def _add(p: list, q: list, s: int = 1) -> list:
    n = max(len(p), len(q))
    return _trim([(p[i] if i < len(p) else 0) + s * (q[i] if i < len(q) else 0) for i in range(n)])


def _reduce(p: list, f: list) -> list:
    """p mod the monic polynomial f."""
    p, n = _trim(p), len(f) - 1
    while len(p) > n:
        c, shift = p[-1], len(p) - 1 - n
        for i, fi in enumerate(f):
            p[shift + i] -= c * fi
        p = _trim(p)
    return p


def _value(p: list, x: Fraction) -> Fraction:
    v = Fraction(0)
    for c in reversed(p):
        v = v * x + c
    return v


def _sign_on(p: list, a: Fraction, b: Fraction) -> int:
    """The sign of p on [a, b] in (0, 1), decided at a: |p(x) - p(a)| <= (b - a) sum_j j |p_j| there."""
    if not p:
        return 0
    pa = _value(p, a)
    assert abs(pa) > (b - a) * sum(j * abs(c) for j, c in enumerate(p)), "sign undecided"
    return 1 if pa > 0 else -1


def isolate_root(f: list, x0: float) -> tuple[Fraction, Fraction]:
    """A rational interval of width 2^-300 in (0, 1) that holds exactly one root of f, found by bisection from x0."""
    a, b = Fraction(x0) - Fraction(1, 10 ** 6), Fraction(x0) + Fraction(1, 10 ** 6)
    fa = _value(f, a)
    assert fa * _value(f, b) < 0
    while b - a > Fraction(1, 2 ** 300):
        m = (a + b) / 2
        fm = _value(f, m)
        assert fm != 0
        if (fm < 0) == (fa < 0):
            a, fa = m, fm
        else:
            b = m
    assert 0 < a < b < 1
    df = [j * c for j, c in enumerate(f)][1:]
    assert abs(_value(df, a)) > (b - a) * sum(j * (j - 1) * abs(c) for j, c in enumerate(f)), "f' may vanish"
    return a, b


def check_tail_ratio(k: int) -> tuple[Fraction, Fraction]:
    """Check the certificate of rho_k and return the interval that isolates it: u > 0 on S satisfies the shift rows
    (L u)(m) = rho (U u)(m) on the nonzero (k+1)-words and the stationarity rows exactly in Q[x]/(f); the weights y
    are positive, A >= 0 on every nonwhite word and A(0^(k+1) 1) > 0."""
    D = TAIL_RATIO[k]
    f = [Fraction(c) for c in D["f"]]
    assert f[-1] == 1
    a, b = isolate_root(f, D["rho"])
    F = lambda p: _reduce([Fraction(c) for c in p], f)
    x_times = lambda p: _reduce([Fraction(0)] + list(p), f) if p else []
    n = k + 2
    words = [format(w, f"0{n}b") for w in range(1, 1 << n)]
    u = {w: [] for w in words} | {w: F(e) for w, e in zip(D["S"], D["u"])}
    assert all(_sign_on(u[w], a, b) > 0 for w in D["S"])
    img = lambda w: "".join(map(str, image(tuple(map(int, w)))))
    for m in (format(v, f"0{k + 1}b") for v in range(1, 1 << (k + 1))):
        Lm = Um = []
        for w in words:
            if w[1:] == m:
                Lm = _add(Lm, u[w])
            if w[:-1] == m:
                Um = _add(Um, u[w])
        assert _reduce(_add(Lm, x_times(Um), -1), f) == [], ("shift row", m)
    for m in (format(v, f"0{k}b") for v in range(1 << k)):
        T = []
        for w in words:
            if img(w) == m:
                T = _add(T, u[w])
            if w[2:] == m:
                T = _add(T, u[w], -1)
        assert _reduce(T, f) == [], ("stationarity row", m)
    zero = "0" * (k + 1)
    y = {m: F(v) for m, v in D["y"].items()} | {zero: []}
    z = {m: F(v) for m, v in D["z"].items()}
    assert len(y) == 1 << (k + 1) and len(z) == 1 << k
    assert all(_sign_on(v, a, b) > 0 for m, v in y.items() if m != zero)
    for w in words:
        A = _reduce(_add(_add(y[w[1:]], x_times(y[w[:-1]]), -1), _add(z[img(w)], z[w[2:]], -1)), f)
        assert _sign_on(A, a, b) >= (1 if w == zero + "1" else 0), ("A", w)
    return a, b


def polynomial_text(f: list) -> str:
    """f, given by its coefficients from degree 0, as text from its leading term."""
    terms = []
    for j in range(len(f) - 1, -1, -1):
        c = f[j]
        if c:
            power = "" if j == 0 else "x" if j == 1 else f"x^{j}"
            body = power if abs(c) == 1 and j else f"{abs(c)}{power}"
            terms.append(("- " if c < 0 else "+ ") + body)
    return " ".join(terms).removeprefix("+ ")


def main() -> None:
    masses = check_k1_upper(200)
    print("range 1, upper bound: an infinite pseudo-measure over Q(sqrt 5), checked exactly on diagonals 0..199 and by "
          f"its tail identities, of mass M = (65 - sqrt 5)/16 = {float(M1):.15f}; on diagonals 0..J-1 its mass is "
          f"M - r^(J-11)/8 (J = 48: {float(masses[48]):.15f})")
    lower = check_k1_lower((26, 30, 40, 48, 64, 100, 150))
    for J, v in lower.items():
        print(f"range 1, J = {J:3d}: {float(v):.15f} <= B_1(J) <= {float(M1 - R ** (J - 11) / 8):.15f}")
    for k in TAIL_RATIO:
        a, b = check_tail_ratio(k)
        print(f"range {k}: least tail ratio rho_{k} = {float(a):.12f}, the root of {polynomial_text(TAIL_RATIO[k]['f'])}"
              " in (0, 1), and weights that bound the fade of every pseudo-measure")


if __name__ == "__main__":
    main()
