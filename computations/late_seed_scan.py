"""Late seeds for every a: the thresholds t_A(a) and R_a, the eventual level R*(a), how each probe acts, and what the
single cell's left edge contributes.

The setting is that of computations/late_seed_cut.py and Rule30Open/Complexity/LateSeedCut.lean. The probes at t are
the white completion and the late seeds (R, d): the completion white except one black cell at t - (a % 2) - 2R - d, with
R <= Rmax, d in {0, 1} and R + d + ceil(a/2) <= t. `LateSep a Rmax t` says that they give the 2^a settings of the cells
x_{-t} .. x_{-t+a-1} pairwise different centers after t steps. computations/late_seed_scan.c runs the a cells of all
settings at once (bit-sliced) from the last time at which every probe is white, with the letters of each seed read off
the single cell's left edge, and refines the classes of settings exactly, in one thread.

* `scan` gives the least Rmax at each t (None when no Rmax up to the cap separates). `thresholds` reads off a scan
  t_A(a), the least t0 from which every scanned t separates, and R_a, the largest least Rmax at t >= t_A(a). `onset` is
  t0(R) = s0(2R + 3) + R + 1 + ceil(a/2), with s0(J) the onset of the period of the low J bits of the left edge
  (`late_seed_cut.edge_period`, period 8 or a divisor of 8 for J <= 400). From t0(R) on, separation with seeds up to R
  holds at t exactly when it holds at t + 8: `lateCen_shift` is an equality for every setting and `nevo . 8` is a
  bijection of the settings, so separation and its failure both shift. So a scan that reaches t0(R_a) + 7 gives t_A(a)
  and R_a over every t (`settled`).
* `phase` gives the least Rmax at the eight times t = 400 .. 407 and R*(a), their largest, with t0(R*(a)), which is below
  400 for every a here, so that the eight values repeat at every later t.
* `info` gives the colliding pairs that the white completion leaves and, for each probe in the order (0,0), (0,1),
  (1,0), ..., the number of settings whose answer differs from the white answer (the flip of the probe) and the
  colliding pairs left after it. `ramp` is the first level whose flip reaches a quarter of the settings, (R, 1) counted
  as R + 1/2; the command also prints R*(a) - a - ramp and the mean drop in log2 of the colliding pairs per probe from
  the ramp on.
* `first_seeds` counts the settings whose answer the seed (0,0) changes and compares the seeds (0,0) and (0,1).
* `last_classes` lists the classes of settings that the probes with R <= Rmax leave, with the cells where they differ.
* Edge modes replace the cells of the single cell's left edge that the probes read: ("white", D0) keeps the depths
  below D0 and makes the deeper ones white, ("periodic", D0, Q) repeats the depths from D0 on with period Q, and
  ("random", SEED) puts fresh pseudorandom cells under every probe, the edge cell black.

    python -m computations.late_seed_scan table 2 13 --thi 120 --rcap 40       # t_A, R_a, R* for a <= 13 (seconds)
    python -m computations.late_seed_scan table 14 18 --thi 200 --rcap 3a     # a = 14 .. 18 (a few minutes)
    python -m computations.late_seed_scan table 19 22 --thi 190 --rcap a+16   # a = 19 .. 22 (about an hour)
    python -m computations.late_seed_scan phase 23 26 --rcap a+14             # R* for a = 23 .. 26 (hours, 1 GB)
    python -m computations.late_seed_scan info 8 22                           # flips, pairs and the ramp at t = 400
    python -m computations.late_seed_scan info 24 24 --rcap 40                # a = 24 (minutes)
    python -m computations.late_seed_scan edge 4 16 white 2 4 8 12 16 30      # the edge white beyond depth D0
    python -m computations.late_seed_scan edge 4 16 periodic 29 1 2 8         # depth-periodic beyond 29, period Q
    python -m computations.late_seed_scan edge 4 18 random 1 2 3              # fresh random cells for every probe
    python -m computations.late_seed_scan first 2 16 --times 2-90,400-407     # (0,0) against white and (0,1)
    python -m computations.late_seed_scan first 17 24 --times 60,400-401      # a = 17 .. 24 at three values of t
    python -m computations.late_seed_scan last 10 401 12                      # the classes left one level below
"""

from __future__ import annotations

import argparse
import re
import subprocess

from fractions import Fraction
from math import log2

from tqdm.auto import tqdm

from computations import late_seed_cut as ls
from computations.c_programs import compiled


Edge = tuple  # ("white", D0), ("periodic", D0, Q) or ("random", SEED); None is the true left edge


def binary() -> str:
    """The C program, compiled on first use."""
    return str(compiled("late_seed_scan", ("-O2", "-march=native", "-w")))


def edge_flags(edge: Edge | None) -> list[str]:
    """The options of the C program for an edge mode."""
    if edge is None:
        return []
    kind = edge[0]
    if kind == "white":
        return ["-m", "3", "-d", str(edge[1])]
    if kind == "periodic":
        return ["-m", "2", "-d", str(edge[1]), "-q", str(edge[2])]
    if kind == "random":
        return ["-m", "1", "-s", str(edge[1])]
    raise ValueError(f"unknown edge mode {edge}")


def run(args: list[str], edge: Edge | None = None) -> str:
    """Run the C program and return what it prints."""
    return subprocess.run([binary(), *edge_flags(edge), *args], check=True, capture_output=True, text=True).stdout


def cap(expr: str, a: int) -> int:
    """A cap on R as given on the command line: a number, or `ka + m` written `3a`, `a+16` or `2a+6`."""
    match = re.fullmatch(r"(\d*)a(?:\+(\d+))?", expr)
    if match:
        return int(match.group(1) or 1) * a + int(match.group(2) or 0)
    return int(expr)


def scan(a: int, thi: int, rcap: int, tlo: int = 0, edge: Edge | None = None) -> dict[int, int | None]:
    """The least Rmax <= rcap at each t = tlo .. thi (tlo = 0 means a + 1), None where no Rmax <= rcap separates."""
    out = run(["scan", str(a), str(a), str(tlo), str(thi), str(rcap)], edge)
    pairs = re.findall(r"(\d+):(-?\d+)", out.split(":", 1)[1])  # (t, least R) in order
    return {int(t): (None if int(R) < 0 else int(R)) for t, R in pairs}


def onset(a: int, R: int) -> int:
    """t0(R) = s0(2R + 3) + R + 1 + ceil(a/2): from here on separation with seeds up to R repeats with period 8."""
    p, s0 = ls.edge_period(2 * R + 3)
    assert 8 % p == 0, "the period of the low bits divides 8 in the range used here"
    return s0 + R + 1 + (a + 1) // 2


def thresholds(a: int, least: dict[int, int | None]) -> tuple[int, int, int, int, bool]:
    """(t_A, R_a, the first t with least R = R_a, t0(R_a), settled) from a scan: t_A is the least t from which every
    scanned t separates, R_a the largest least R at t >= t_A, and settled says that the scan reaches t0(R_a) + 7."""
    ts = sorted(least)
    fails = [t for t in ts if least[t] is None]
    t_a = (max(fails) + 1) if fails else ts[0]
    above = {t: least[t] for t in ts if t >= t_a}
    r_a = max(above.values())
    first = min(t for t, R in above.items() if R == r_a)
    t0 = onset(a, r_a)
    return t_a, r_a, first, t0, ts[-1] >= t0 + 7


def phase(a: int, rcap: int, tbase: int = 400, edge: Edge | None = None) -> list[int | None]:
    """The least Rmax <= rcap at t = tbase .. tbase + 7, None where none separates."""
    out = run(["phase", str(a), str(a), str(tbase), str(rcap)], edge)
    values = out.split(":", 1)[1].split("max=")[0].split()
    return [None if int(v) < 0 else int(v) for v in values]


def r_star(values: list[int | None]) -> int | None:
    """R*(a), the largest least Rmax over the eight phases, None if some phase fails."""
    return None if None in values else max(values)


def info(a: int, t: int, rcap: int) -> list[tuple[int, int, int, int]]:
    """Per probe in the order (0,0), (0,1), (1,0), ...: (R, d, flip, pairs), the number of settings whose answer differs
    from the white answer and the colliding pairs after the probe; the first entry is the white probe, R = d = -1."""
    rows = []
    for line in run(["info", str(a), str(a), str(t), str(rcap)]).splitlines():
        if "white" in line:
            rows.append((-1, -1, 0, int(re.search(r"pairs=(\d+)", line).group(1))))
        else:
            R, d, flip, pairs = re.search(r"\((\d+),(\d+)\) flip=(\d+) classes=\d+ pairs=(\d+)", line).groups()
            rows.append((int(R), int(d), int(flip), int(pairs)))
    return rows


def ramp(a: int, rows: list[tuple[int, int, int, int]]) -> Fraction | None:
    """The first level R + d/2 whose flip reaches a quarter of the 2^a settings."""
    for R, d, flip, _ in rows[1:]:
        if 4 * flip >= 1 << a:
            return R + Fraction(d, 2)
    return None


def first_seeds(a: int, tlo: int, thi: int) -> dict[int, tuple[int, bool]]:
    """At each t = tlo .. thi with T1 = t - ceil(a/2) >= 1: (the number of settings whose answer the seed (0,0) changes
    against the white answer, whether the seeds (0,0) and (0,1) give every setting the same answer)."""
    out = run(["first", str(a), str(a), str(tlo), str(thi)])
    return {int(t): (int(f), s == "1") for t, f, s in re.findall(r"(\d+):(\d+):([01])", out.split(":", 1)[1])}


def last_classes(a: int, t: int, r_max: int) -> list[list[int]]:
    """The classes of more than one setting P < 2^a that the probes with R <= r_max leave at t, each sorted."""
    m = min(t, (a + 1) // 2 + r_max + 1)
    cols = [ls.late_col(a, m, ls.nevo(r, t - m)) for r in ls.probe_list(a, t, r_max)]  # (probes,) ints of 2^a bits
    of_value = {ls.nevo(P, t - m): P for P in range(1 << a)}  # the white stretch is a bijection of the settings
    groups: dict[tuple[int, ...], list[int]] = {}
    for v in range(1 << a):
        groups.setdefault(tuple((c >> v) & 1 for c in cols), []).append(of_value[v])
    return sorted(sorted(g) for g in groups.values() if len(g) > 1)


def differing_cells(a: int, cls: list[int]) -> list[int]:
    """The offsets k of the cells x_{-t+k} on which the settings of a class are not all equal."""
    return [k for k in range(a) if len({(P >> k) & 1 for P in cls}) > 1]


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("command", choices=["table", "phase", "info", "edge", "first", "last"])
    parser.add_argument("args", nargs="*")
    parser.add_argument("--thi", type=int, default=120)
    parser.add_argument("--rcap", help="the cap on R: a number, or ka + m written 3a, a+16 or 2a+6")
    parser.add_argument("--tbase", type=int, default=400)
    parser.add_argument("--t", type=int, default=400)
    parser.add_argument("--times", default="2-80,400-407")
    args = parser.parse_args()
    if args.command == "table":
        a0, a1 = int(args.args[0]), int(args.args[1])
        args.rcap = args.rcap or "2a+6"
        print("a  t_A  R_a  R*  R_a/a  t_A/a  least R at t_A (T1 - it)  first t of R_a  t0(R_a)  settled  "
              "phases t = 400 .. 407")
        for a in tqdm(range(a0, a1 + 1), desc="a", leave=False):
            rc = cap(args.rcap, a)
            least = scan(a, args.thi, rc)
            t_a, r_a, first, t0, ok = thresholds(a, least)
            ph = phase(a, rc, args.tbase)
            at_start = f"{least[t_a]} ({t_a - (a + 1) // 2 - least[t_a]})"
            print(f"{a}  {t_a}  {r_a}  {r_star(ph)}  {r_a / a:.2f}  {t_a / a:.2f}  {at_start}  {first}  {t0}  {ok}  {ph}")
    if args.command == "phase":
        args.rcap = args.rcap or "2a+6"
        for a in range(int(args.args[0]), int(args.args[1]) + 1):
            ph = phase(a, cap(args.rcap, a), args.tbase)
            star = r_star(ph)
            print(f"a={a}: least R at t = {args.tbase} .. {args.tbase + 7}: {ph}, R* = {star}, "
                  f"t0(R*) = {onset(a, star) if star is not None else None}")
    if args.command == "info":
        args.rcap = args.rcap or "60"
        for a in tqdm(range(int(args.args[0]), int(args.args[1]) + 1), desc="a", leave=False):
            rows = info(a, args.t, cap(args.rcap, a))
            drops = [log2(p0 / p1) for (*_, p0), (*_, p1) in zip(rows, rows[1:]) if p1 > 0]  # (probes - 1,)
            r = ramp(a, rows)
            star = r_star(phase(a, cap(args.rcap, a), args.tbase))
            after = [x for (R, d, *_), x in zip(rows[1:], drops) if r is not None and R + Fraction(d, 2) >= r]
            print(f"a={a} t={args.t}: pairs left by white 2^{log2(rows[0][3]):.3f}; "
                  f"flip of (0,0) = {rows[1][2]} of 2^{a} (2^{log2(rows[1][2]):.2f}); "
                  f"ramp {float(r) if r is not None else None}; least R at t {max(R for R, *_ in rows)}; "
                  f"R* {star}; R* - a - ramp = {float(star - a - r) if None not in (r, star) else None}; "
                  f"mean log2 pair drop from the ramp on {sum(after) / len(after) if after else 0:.2f}")
            print("  flips: " + " ".join(f"({R},{d}):{f}" for R, d, f, _ in rows[1:]))
            print("  log2 pair drops: " + " ".join(f"{x:.2f}" for x in drops))
    if args.command == "edge":
        a0, a1, kind = int(args.args[0]), int(args.args[1]), args.args[2]
        params = [int(x) for x in args.args[3:]]
        args.rcap = args.rcap or "60"
        if kind == "periodic":
            edges = [("periodic", params[0], q) for q in params[1:]]
        else:
            edges = [(kind, x) for x in params]
        for edge in [None, *edges]:
            print(f"edge {edge if edge else 'true'}:")
            for a in range(a0, a1 + 1):
                ph = phase(a, cap(args.rcap, a), args.tbase, edge)
                print(f"  a={a}: {ph}, R* = {r_star(ph)}")
    if args.command == "first":
        for a in range(int(args.args[0]), int(args.args[1]) + 1):
            res: dict[int, tuple[int, bool]] = {}
            for part in args.times.split(","):
                lo, _, hi = part.partition("-")
                res.update(first_seeds(a, int(lo), int(hi or lo)))
            flips = sorted({f for f, _ in res.values()})
            same = sorted({s for _, s in res.values()})
            print(f"a={a}: settings whose answer (0,0) changes: {flips} (2^ceil(a/2) = {2 ** ((a + 1) // 2)}); "
                  f"(0,0) and (0,1) give the same answers: {same}; {len(res)} values of t")
    if args.command == "last":
        a, t, r_max = (int(x) for x in args.args[:3])
        for cls in last_classes(a, t, r_max):
            cells = ["".join(str((P >> k) & 1) for k in range(a)) for P in cls]  # x_{-t} .. x_{-t+a-1}
            print(f"class {cls}, cells x_(-t) .. x_(-t+{a - 1}) = {cells}: differ at x_(-t+k) for k in "
                  f"{differing_cells(a, cls)}")


if __name__ == "__main__":
    main()
