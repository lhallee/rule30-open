"""Tests of computations.local_phases: the images of one block against the images of the whole game, the parameters of
every phase against the components of the game, and the generator against BitBlocksLocal.lean."""

from __future__ import annotations

import re
import numpy as np

from computations import bit_game, game
from references import ROOT


def one_block(table: int, width: int) -> np.ndarray:
    """The canonical bits of a table of one block, as the nodes of shape (2^K,) of one phase."""
    data = np.frombuffer(table.to_bytes((1 << (width + 2)) // 8 + 1, "little"), dtype=np.uint8)
    return np.unpackbits(data, bitorder="little")[:1 << width].astype(bool)  # (2^K,)


def test_reach_at() -> None:
    """`reach_at`, which takes images on the tables of the block of one cell with the shifts and masks of
    `bit_game.BitTables`, is at every phase the set of nodes of that phase among the images of every node of the game,
    taken on the moves of `game.game_moves`."""
    from computations import local_phases
    for block, width in (("0001", 5), ("00101", 4), ("0110111", 4), ("1", 3)):
        source, target, _ = game.game_moves(block, width)  # (2 p n,), (2 p n,)
        reached = np.ones(len(block) << width, dtype=bool)  # (p n,)
        for steps in range(9):
            for phase in range(len(block)):
                nodes = one_block(local_phases.reach_at(block, width, steps, phase), width)  # (n,)
                assert (nodes == reached[phase << width:(phase + 1) << width]).all(), (block, steps, phase)
            image = np.zeros_like(reached)  # (p n,)
            image[target[reached[source]]] = True
            reached = image


def test_phase_parameters() -> None:
    """Up to period 11 at width 6, `phase_parameters` gives parameters exactly when `game.bad_pairs` finds no component
    of the game showing both values of the left column at a phase, for 11 blocks. Then `bit_game.criterion` passes with
    the most images of any phase and needs at most the most rounds; a phase with no images needs the rounds of
    `bit_game.phase_rounds`; and the check of each phase passes with its images and rounds and fails with one image
    fewer."""
    from computations import local_phases
    width, decided = 6, 0
    for period in range(2, 12):
        for pattern in game.necklaces(period):
            try:
                parameters = local_phases.phase_parameters(pattern, width)
            except ValueError:
                parameters = None
            assert (parameters is not None) == (game.bad_pairs(pattern, width) == 0), pattern
            if parameters is None:
                continue
            decided += 1
            ok, _, most, _ = bit_game.criterion(pattern, width, max(steps for steps, _, _ in parameters))
            assert ok and most <= max(rounds for _, rounds, _ in parameters), pattern
            plain = bit_game.phase_rounds(pattern, width)
            for phase, (steps, rounds, _) in enumerate(parameters):
                assert steps > 0 or rounds == plain[phase], (pattern, phase)
                assert local_phases.local_check(pattern, width, steps, rounds, phase), (pattern, phase)
                assert steps == 0 or not local_phases.local_check(pattern, width, steps - 1, rounds, phase), phase
    assert decided == 11


def test_bit_blocks_local() -> None:
    """BitBlocksLocal.lean: its list holds the blocks of `BLOCKS` with their widths; `header`, `lean_block` given the
    images and rounds of every phase as the module states them, and `footer` print its text; and for the block
    1 0^8 1 0^15, the images of `reach_at` at each phase show one value of the left column exactly when the module
    gives the phase no rounds (the kernel checks every phase)."""
    from computations import local_phases
    text = (ROOT / "Rule30Open" / "Columns" / "BitBlocksLocal.lean").read_text(encoding="utf-8")
    listed = {bits: int(width) for n, bits, width in re.findall(r"\(\((\d+), 0b([01]+)\), (\d+)\)", text)
              if len(bits) == int(n)}
    assert listed == local_phases.BLOCKS
    assert text.startswith(local_phases.header("BitBlocksLocal", local_phases.BLOCKS))
    assert text.rstrip().endswith(local_phases.footer(local_phases.BLOCKS))
    stated = {}
    for block, width in local_phases.BLOCKS.items():
        found = re.findall(rf"localCheck \(wordOf {len(block)} 0b{block}\) {width} (\d+) (\d+) 300 (\d+) = true", text)
        stated[block] = [(int(steps), int(rounds), 0) for steps, rounds, _ in found]
        assert [int(phase) for *_, phase in found] == list(range(len(block)))
        assert local_phases.lean_block(block, width, stated[block]) in text
    block = "0000000000000001000000001"
    width, cells = local_phases.BLOCKS[block], np.array([int(bit) for bit in block])  # (p,)
    first = np.arange(1 << width) & 1  # (n,), the cell next to the repeating column
    for phase, (steps, rounds, _) in enumerate(stated[block]):
        nodes = one_block(local_phases.reach_at(block, width, steps, phase), width)  # (n,)
        value = cells[(phase + 1) % len(block)] ^ (cells[phase] | first)  # (n,), the left column
        assert (len(set(value[nodes].tolist())) <= 1) == (rounds == 0), phase


def test_sparse_local() -> None:
    """SparseLocalA.lean to SparseLocalI.lean: each lists the blocks of its entry of `SPARSE` with their widths, and
    `header` and `footer` print its text; the game excludes each of the 34 blocks at its width and not at one cell
    fewer (`game.bad_pairs`); and the checks of SparseLocalI are those that `lean_block` prints with the images and
    rounds of `phase_parameters`."""
    from computations import local_phases
    for module, blocks in local_phases.SPARSE.items():
        text = (ROOT / "Rule30Open" / "Columns" / f"{module}.lean").read_text(encoding="utf-8")
        listed = {bits: int(width) for n, bits, width in re.findall(r"\(\((\d+), 0b([01]+)\), (\d+)\)", text)
                  if len(bits) == int(n)}
        assert listed == blocks, module
        assert text.startswith(local_phases.header(module, blocks))
        assert text.rstrip().endswith(local_phases.footer(blocks, local_phases.list_name(module)))
        for block, width in blocks.items():
            assert game.bad_pairs(block, width) == 0 < game.bad_pairs(block, width - 1), block
        if module == "SparseLocalI":
            for block, width in blocks.items():
                assert local_phases.lean_block(block, width, local_phases.phase_parameters(block, width)) in text
