"""Tests of computations.edge_tree: the C tree walk against the Python tree of `light_return_words`, whole for small
periods and level by level on several limbs, the deepest walk, of the whole tree or within a budget of paths, against
Phi applied to the number it spells, the walk in threads against the walk on one thread, and the subtrees at period
doublings against a walk in Python and the model's laws against exact values."""

from __future__ import annotations

import math

from computations import edge_tree as module
from computations.light_return_words import alternating, branch_tree, children, fertility_counts


def python_levels(L: int, limit: int) -> tuple[int, int]:
    """(nodes, depth) of the levels 0..limit of the tree from (P, P), breadth first with `children`."""
    P = alternating(L)
    level = [(P, P)]
    nodes, depth = 1, 0
    for _ in range(limit):
        level = [child for state in level for child in children(state, L)]
        if not level:
            break
        nodes += len(level)
        depth += 1
    return nodes, depth


def test_whole_trees_against_python() -> None:
    """Every word length to 64, and 96 and 160, whose last limb is half full: nodes and depth as `branch_tree`, and the
    counts of Lemma 3 as `fertility_counts`."""
    for L in (2, 4, 6, 8, 10, 12, 16, 20, 24, 32, 64, 96, 160):
        nodes, leaves, depth = module.tree(L)
        assert (nodes, depth) == branch_tree(L)
        assert leaves == (nodes + 1) // 2  # every inner node has two children
        assert module.fertility(L) == fertility_counts(L)


def test_levels_on_several_limbs() -> None:
    """The first levels for words of 2, 3 and 5 limbs against the breadth-first count in Python."""
    for L, limit in ((128, 22), (192, 22), (320, 18)):
        nodes, _, depth = module.tree(L, limit)
        assert (nodes, depth) == python_levels(L, limit)


def test_orbits_against_the_whole_tree() -> None:
    """The walk by orbits of the even rotations gives the counts of the walk of every node, on whole trees and on the
    first levels of trees of 2 to 8 limbs, and visits fewer paths where the tree is not trivial."""
    for L in (2, 4, 6, 8, 10, 12, 16, 20, 24, 32, 64, 96, 160):
        assert module.tree(L, orbit=True) == module.tree(L)
        assert module.fertility(L, orbit=True) == module.fertility(L)
    for L, limit in ((128, 22), (192, 22), (256, 26), (320, 18), (512, 14)):
        assert module.tree(L, limit, orbit=True) == module.tree(L, limit)
    assert module.visits(64, orbit=True) < module.visits(64)


def test_deepest_walk_spells_a_point_of_the_cycle() -> None:
    """The deepest walk of T_64 has 103 edges, and the y it spells satisfies Phi^64(y) = y to its last bit; changing
    the walk's last word breaks that."""
    words = module.deepest_walk(64)
    assert len(words) == 104
    _, n, ok = module.walk_point(64, words)
    assert ok and n == 106
    _, _, broken = module.walk_point(64, words[:-1] + [words[-1] ^ 1])
    assert not broken
    words = module.deepest_walk(64, orbit=True)
    assert len(words) == 104 and module.walk_point(64, words)[2]


def test_walk_within_a_budget() -> None:
    """With a budget larger than the tree the walk completes and gives the deepest walk; at L = 256 a budget of 10^6
    paths stops it at depth 5,369, beyond the depth 2,032 of T_128, and Phi applied 256 times to the odd y its walk
    spells gives y back to the last bit, with y = 1 modulo 8, so y is neither 1/3 nor -1/3."""
    stopped, words = module.deepest_within(64, 10**6)
    assert not stopped and words == module.deepest_walk(64, orbit=True)
    stopped, words = module.deepest_within(256, 10**6)
    assert stopped and len(words) == 5370
    y, n, ok = module.walk_point(256, words)
    assert ok and n == 5372 and y % 8 == 1
    z, mask = y, (1 << n) - 1
    for _ in range(256):
        z = (z ^ ((z << 1) | (z << 2))) & mask
    assert z == y


def test_walk_in_tasks() -> None:
    """Split among one or four threads, with splits small enough that tasks are given away often, the walk by orbits
    gives the counts of the walk on one thread for whole trees of one to three limbs; a walk of T_256 with a time limit
    says that it stopped, and its counts are those of some paths of the tree."""
    for L, split in ((16, 1), (32, 2), (64, 5), (96, 3), (128, 64), (160, 7)):
        for threads in (1, 4):
            run = module.walk_in_tasks(L, split, threads=threads)
            assert (run.nodes, run.leaves, run.depth) == module.tree(L, orbit=True)
            assert run.visited == module.visits(L, orbit=True) and not run.stopped
    run = module.walk_in_tasks(256, 1 << 16, seconds=0.1, threads=2)
    assert run.stopped and 0 < run.depth < run.visited <= run.nodes and run.leaves < run.nodes


def python_doublings(L: int) -> list[tuple[int, int]]:
    """(size, depth) of each subtree of T_L that starts at a word that is not L/2-periodic under a state whose two words
    are, by a recursive walk in Python with `children`."""
    N, P = L // 2, alternating(L)

    def periodic(x: int) -> bool:
        return x >> N == x & ((1 << N) - 1)

    def size_depth(state: tuple[int, int]) -> tuple[int, int]:
        size, depth = 1, 0
        for child in children(state, L):
            s, d = size_depth(child)
            size, depth = size + s, max(depth, d + 1)
        return size, depth

    found: list[tuple[int, int]] = []

    def walk(state: tuple[int, int]) -> None:
        for child in children(state, L):
            if periodic(child[1]):
                walk(child)
            else:
                found.append(size_depth(child))

    walk((P, P))
    return found


def test_doubling_subtrees() -> None:
    """At L = 32 the subtrees at period doublings are those of a walk in Python; at L = 64 the walk by orbits gives the
    subtrees of the walk of every node, and with the copy of T_32 they hold every node of T_64; the model's tail, the
    exact law of the critical binary tree, and the median of the Levy law agree with known values, and the model's
    chance of a size is one minus the quantile that gives it."""
    assert sorted((z, d) for z, d, m in module.doubling_subtrees(32, orbit=False)) == sorted(python_doublings(32))
    by_orbit = sorted((z, d) for z, d, m in module.doubling_subtrees(64) for _ in range(m))
    assert by_orbit == sorted((z, d) for z, d, _ in module.doubling_subtrees(64, orbit=False))
    assert sum(z for z, _ in by_orbit) + module.tree(32)[0] == module.tree(64)[0]
    assert module.critical_tail_exact(1) == 1.0 and module.critical_tail_exact(3) == 0.5
    assert math.isclose(module.critical_tail_exact(5), 3 / 8)
    assert math.isclose(module.critical_tail_exact(10001), module.critical_tail(10001), rel_tol=1e-3)
    assert math.isclose(module.levy_quantile(0.5), 2.19811, rel_tol=1e-4)
    for q in (0.25, 0.5, 0.75):
        assert math.isclose(module.predicted_tail(32, module.predicted_size(32, q)), 1 - q, rel_tol=1e-6)
