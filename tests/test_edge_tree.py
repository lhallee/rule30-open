"""Tests of computations.edge_tree: the C tree walk against the Python tree of `light_return_words`, whole for small
periods and level by level on several limbs, and the deepest walk against Phi applied to the number it spells."""

from __future__ import annotations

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
