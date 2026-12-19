"""Tests of computations.edge_tree_orbit: the walk by orbits against the C walk of `edge_tree`, the cuts and the walk
that skips them along the cut tree against a recount by an independent walk on bit lists, and the cut paths of the
module against the same recount."""

from __future__ import annotations

import re

from pathlib import Path

import pytest

from computations import edge_tree
from computations import edge_tree_orbit as module


ROOT = Path(__file__).resolve().parent.parent
LEAN = ROOT / "Rule30Open" / "Frames" / "EdgeTreeOrbit.lean"


def bits_of(x: int, n: int) -> list[int]:
    return [(x >> i) & 1 for i in range(n)]


def number(bits: list[int]) -> int:
    return sum(b << i for i, b in enumerate(bits))


def own_children(k: int, s: int, v: int, w: int) -> list[tuple[int, int, int]] | None:
    """The children (bit, s, next column) of a state, on lists of bits: the parity of w or v, the next column as a
    running parity from bit 0 white or black, and rotations as list slices."""
    n = 1 << k
    g = [a | b for a, b in zip(bits_of(w, n), bits_of(v, n))]
    if sum(g) % 2 == 1:
        return []
    sols = []
    for start in (0, 1):
        col, x = [], start
        for i in range(n):
            col.append(x)
            x ^= g[i]
        sols.append(col)
    r = s % n
    rot = [col[r:] + col[:r] for col in sols]
    if rot[0] == sols[0] and rot[1] == sols[1]:
        return [(0, s, number(sols[0])), (1, s, number(sols[1]))]
    if rot[0] == sols[1] and rot[1] == sols[0]:
        return [(0, 2 * s, number(sols[0]))]
    return None


def own_follow(k: int, length: int, bits: int) -> tuple[int, int, int]:
    """The state (s, v, w) at the end of a cut path from the branch state, by `own_children`."""
    root = module.alt_mask(False, 1 << k)
    s, v, w = 2, root, root
    for level in range(length):
        kids = own_children(k, s, v, w)
        assert kids, "a cut path leaves the tree"
        choice = kids[(bits >> level) & 1] if len(kids) == 2 else kids[0]
        s, v, w = choice[1], w, choice[2]
    return s, v, w


def own_size(k: int, s: int, v: int, w: int) -> int:
    """Nodes of the walk by orbits from a state, by `own_children`."""
    count, stack = 0, [(s, v, w)]
    while stack:
        s, v, w = stack.pop()
        count += 1
        kids = own_children(k, s, v, w)
        assert kids is not None
        stack.extend((c[1], w, c[2]) for c in kids)
    return count


def test_walk_against_the_c_walk() -> None:
    """Nodes and depth of the walk by orbits, against `edge_tree` in C, and the children against the list version."""
    for k in (2, 3, 4, 5, 6):
        L = 1 << k
        walk = module.orbit_walk(k, edge_tree.tree(L)[2] + 1)
        assert walk.visits == edge_tree.visits(L, orbit=True)
        assert walk.depth == edge_tree.tree(L)[2]
    root = module.alt_mask(False, 64)
    assert module.children(6, 2, root, root) == own_children(6, 2, root, root)


def test_fuel_is_exact() -> None:
    """The walk at period 64 needs fuel 104, one more than the depth 103."""
    assert module.orbit_walk(6, 104).visits == 2722
    with pytest.raises(ValueError):
        module.orbit_walk(6, 103)


def test_cuts_at_period_64() -> None:
    """Small budgets at period 64: disjoint cuts, each of the size an independent walk finds, a rest within the
    budget, and runs within the budget."""
    for budget in (1000, 1500):
        walk = module.orbit_walk(6, 104, threshold=module.THRESHOLD)
        cuts = module.choose_cuts(walk, budget)
        assert cuts
        paths = [p for p, _ in cuts]
        for (l1, b1) in paths:
            for (l2, b2) in paths:
                if (l1, b1) != (l2, b2) and l1 <= l2:
                    assert b2 & ((1 << l1) - 1) != b1, "a cut lies inside another"
        for (length, bits), size in cuts:
            assert size == own_size(6, *own_follow(6, length, bits)) <= budget
        assert module.rest_size(walk, cuts) <= budget
        for start, count in module.chunks(cuts, budget):
            part = cuts[start:start + count]
            assert count == 1 or sum(size + length for (length, _), size in part) <= budget


def own_down(tree: tuple, bit: int) -> tuple:
    """The module's `CutTree.down`: the cut paths below the child with the given bit."""
    if tree[0] == "seg":
        _, levels, bits, below = tree
        if bits & 1 != bit:
            return ("none",)
        return below if levels == 0 else ("seg", levels - 1, bits >> 1, below)
    if tree[0] == "fork":
        return tree[2] if bit else tree[1]
    return ("none",)


def own_rest(k: int, s: int, v: int, w: int, tree: tuple) -> int:
    """Nodes that the module's `deadOT` walks from a state with the cut tree `tree`, by `own_children`; forks only
    where the walk has two children."""
    if tree[0] == "cut":
        return 0
    if tree[0] == "none":
        return own_size(k, s, v, w)
    kids = own_children(k, s, v, w)
    assert kids is not None
    if len(kids) == 1:
        assert tree[0] == "seg", "a fork where the walk has one child"
        return 1 + own_rest(k, kids[0][1], w, kids[0][2], own_down(tree, tree[2] & 1))
    return 1 + sum(own_rest(k, c[1], w, c[2], own_down(tree, c[0])) for c in kids)


def test_cut_tree_at_period_64() -> None:
    """The cut tree holds exactly the cut paths, and the walk that skips them along it has the size of the rest."""
    root = module.alt_mask(False, 64)
    for budget in (1000, 1500):
        walk = module.orbit_walk(6, 104, threshold=module.THRESHOLD)
        cuts = module.choose_cuts(walk, budget)
        tree = module.cut_tree([path for path, _ in cuts])
        assert sorted(module.tree_paths(tree)) == sorted(path for path, _ in cuts)
        assert own_rest(6, 2, root, root, tree) == module.rest_size(walk, cuts)


def test_module_cut_paths() -> None:
    """The cut list of the module: the first and the last cut path end inside the tree at period 128, at subtrees
    of at most the budget, the cut tree printed holds exactly these paths, and the module's walk of the rest is stated
    with the generator's fuel."""
    text = LEAN.read_text()
    block = text[text.index("def cuts : List (Nat × Nat) := ["):]
    block = block[:block.index("]")]
    paths = [(int(a), int(b)) for a, b in re.findall(r"\((\d+), (\d+)\)", block)]
    assert len(paths) == 286
    for length, bits in (paths[0], paths[-1]):
        assert own_size(7, *own_follow(7, length, bits)) <= module.BUDGET
    assert module.tree_paths(module.cut_tree(paths)) == paths
    assert "\n\n".join(module.lean_tree(module.cut_tree(paths))) in text
    assert f"deadOT {module.K} {module.FUEL} cutTree 2" in text
    assert module.PROOFS in text
