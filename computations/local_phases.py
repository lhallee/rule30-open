"""The finite game checked phase by phase with the images of one block, as `Rule30Open.Columns.LocalPhases` checks it
in the kernel, and the module `Rule30Open.Columns.BitBlocksLocal` of the three blocks it excludes.

`BitPhases.phaseCheck` refines, at phase φ, the nodes of phase φ among `D` images of every node. A move of the game
takes a node of each phase to a node of the next phase, so these nodes are the `D` images of the nodes of phase φ - D,
taken one phase at a time through the phases φ - D, ..., φ - 1. `LocalPhases.reachAt` computes them that way, on the
tables of one block, and `reach_at` does the same here with the tables of `bit_game.BitTables` for the block of one
cell.
`phase_parameters` gives each phase its own numbers of images and rounds, from the moves of `game.game_moves`: the
fewest images after which the nodes of the phase show one value of the column left of the repeating one; or, at a phase
where both values stay in every image, the fewest rounds of the refinement of `BitGame.refine` from the nodes left once
the images stop changing, with the fewest images after which that many rounds suffice.

`BLOCKS` holds the blocks 1 0^8 1 0^10, 1 0^4 1 0^15 and 1 0^8 1 0^15, each as its least rotation, with the least width
at which `game.bad_pairs` finds that the game excludes it.

    python -m computations.local_phases   # each block's least width and the parameters of every phase, about 45 s
    python -m computations.local_phases --lean BitBlocksLocal > Rule30Open/Columns/BitBlocksLocal.lean   # about 40 s
"""

from __future__ import annotations

import argparse
import itertools
import sys
import textwrap
import numpy as np

from tqdm.auto import tqdm

from computations import bit_game, game
from computations.cyclic_words import least_rotation


# The blocks 1 0^8 1 0^10, 1 0^4 1 0^15 and 1 0^8 1 0^15, each as its least rotation, with the least width at which the
# game excludes it (`game.bad_pairs` is positive at every smaller width).
BLOCKS = {"00000000001000000001": 16, "000000000000000100001": 16, "0000000000000001000000001": 15}
# The search fuel of every check, as in the BitPhases modules; `phase_parameters` asks every closure to be shorter.
FUEL = 300


def phase_of_nodes(block: str, width: int) -> np.ndarray:
    """The phase of every node of the game, in the order of `game.game_moves`."""
    return np.arange(len(block) << width) >> width  # (p n,)


def image(reached: np.ndarray, source: np.ndarray, target: np.ndarray) -> np.ndarray:
    """The nodes that one move reaches from the nodes of `reached`."""
    # reached: (p n,); source, target: (2 p n,)
    out = np.zeros(reached.size, dtype=bool)  # (p n,)
    out[target[reached[source]]] = True
    return out  # (p n,)


def closure(seed: np.ndarray, source: np.ndarray, target: np.ndarray) -> tuple[np.ndarray, int]:
    """The nodes that walks of one move or more along source -> target reach from `seed`, and the number of searches
    `BitGame.bfsF` makes to find them, the last of which finds nothing new."""
    # seed: (p n,); source, target: (2 p n,), the moves in the direction searched
    found = np.zeros(seed.size, dtype=bool)  # (p n,)
    frontier, steps = seed.copy(), 0  # (p n,)
    while frontier.any():
        frontier = image(frontier, source, target) & ~found
        found |= frontier
        steps += 1
    return found, steps  # (p n,)


def refinement(block: str, width: int, seed: np.ndarray, phase: int) -> tuple[int | None, int]:
    """The rounds after which the refinement of `BitGame.refine` at `phase`, from the nodes of `seed` at that phase
    split by the value of the left column, empties one side, or None if a round changes nothing while both sides
    remain; and the longest closure it searches, in steps."""
    # seed: (p n,)
    source, target, column = game.game_moves(block, width)  # (2 p n,), (2 p n,), (p n,)
    here = seed & (phase_of_nodes(block, width) == phase)  # (p n,)
    ones, zeros = here & column, here & ~column  # (p n,), (p n,)
    rounds, longest = 0, 0
    while ones.any() and zeros.any():
        (fz, s1), (fo, s2) = closure(zeros, source, target), closure(ones, source, target)
        (bz, s3), (bo, s4) = closure(zeros, target, source), closure(ones, target, source)
        longest = max(longest, s1, s2, s3, s4)
        new_zeros, new_ones = zeros & fo & bo, ones & fz & bz  # (p n,), (p n,)
        rounds += 1
        if (new_zeros == zeros).all() and (new_ones == ones).all():
            return None, longest
        zeros, ones = new_zeros, new_ones
    return rounds, longest


def phase_parameters(block: str, width: int, progress: bool = False) -> list[tuple[int, int, int]]:
    """For each phase of `block` at `width`, the images `D`, the rounds and the longest closure of its check
    `localCheck`: the fewest images after which the nodes of the phase show one value of the left column, with no
    rounds; or, where both values stay in every image, the rounds of the refinement from the nodes left once the images
    stop changing and the fewest images after which that many rounds suffice. Raises if some phase keeps both values
    through every round, which happens exactly when the game does not exclude the block at this width, or if a closure
    needs the whole fuel."""
    source, target, column = game.game_moves(block, width)  # (2 p n,), (2 p n,), (p n,)
    period, phase_of = len(block), phase_of_nodes(block, width)  # (p n,)
    first: list[int | None] = [None] * period
    reached, count = np.ones(column.size, dtype=bool), 0  # (p n,)
    bar = tqdm(desc=f"images of {block}", file=sys.stderr, disable=not progress)
    while True:
        for phase in range(period):
            here = reached & (phase_of == phase)  # (p n,)
            if first[phase] is None and not ((here & column).any() and (here & ~column).any()):
                first[phase] = count
        after = image(reached, source, target)  # (p n,)
        if all(d is not None for d in first) or (after == reached).all():
            break
        reached, count = after, count + 1
        bar.update()
    bar.close()
    out = [(d, 0, 0) for d in first]
    open_phases = [phase for phase in range(period) if first[phase] is None]
    if open_phases:
        # every image up to the set where the images stop changing, which `count` images reach
        sets = [np.ones(column.size, dtype=bool)]  # [(p n,)]
        for _ in range(count):
            sets.append(image(sets[-1], source, target))
        for phase in tqdm(open_phases, desc=f"rounds of {block}", file=sys.stderr, disable=not progress):
            least, _ = refinement(block, width, sets[count], phase)
            if least is None:
                raise ValueError(f"{block} at width {width}: both values stay at phase {phase}")
            low, high = 0, count  # the rounds only fall as the images shrink, so search the fewest images
            while low < high:
                mid = (low + high) // 2
                rounds, _ = refinement(block, width, sets[mid], phase)
                if rounds is not None and rounds <= least:
                    high = mid
                else:
                    low = mid + 1
            rounds, longest = refinement(block, width, sets[low], phase)
            out[phase] = (low, least, longest)
    if max(longest for _, _, longest in out) >= FUEL:
        raise ValueError(f"{block} at width {width}: a closure needs the whole fuel {FUEL}")
    return out  # type: ignore[return-value]


def reach_at(block: str, width: int, steps: int, phase: int) -> int:
    """`LocalPhases.reachAt`: the nodes of phase `phase` after `steps` images of every node, as a table of one block.
    They are the images of every node of phase `phase - steps`, taken one phase at a time, each with the step of the
    block of one cell that the phase it leaves reads, on the tables of `bit_game.BitTables`."""
    period = len(block)
    tables = {cell: bit_game.BitTables(cell, width) for cell in set(block)}
    table = tables[block[0]].full  # every node
    for k in range(steps):
        before = (phase - steps + k) % period
        table = tables[block[before]].post(table)
    return table


def local_check(block: str, width: int, steps: int, rounds: int, phase: int) -> bool:
    """The check of `localCheck` at `phase` on the moves of the game: `steps` images of every node, then the refinement,
    which must empty one side within `rounds` rounds."""
    source, target, _ = game.game_moves(block, width)  # (2 p n,), (2 p n,)
    reached = np.ones(len(block) << width, dtype=bool)  # (p n,)
    for _ in range(steps):
        reached = image(reached, source, target)
    needed, _ = refinement(block, width, reached, phase)
    return needed is not None and needed <= rounds


def lean_block(block: str, width: int, parameters: list[tuple[int, int, int]]) -> str:
    """The checks of one block in `BitBlocksLocal`: one kernel check of `localCheck` per phase, with its images and
    rounds and fuel 300, and one theorem that gathers them."""
    period, word = len(block), f"(wordOf {len(block)} 0b{block})"
    out = [f"set_option maxHeartbeats 0 in\ntheorem w{block}_{phase} : localCheck {word} {width} {steps} {rounds} "
           f"{FUEL} {phase} = true := by\n  decide +kernel\n" for phase, (steps, rounds, _) in enumerate(parameters)]
    cases = "".join(f"  | {phase}, _ => ⟨{steps}, {rounds}, {FUEL}, w{block}_{phase}⟩\n"
                    for phase, (steps, rounds, _) in enumerate(parameters))
    out.append(f"/-- Every phase of `{block}` at width {width}. -/\ntheorem w{block} : ∀ φ, φ < {period} → ∃ D rounds "
               f"fuel,\n    localCheck {word} {width} D rounds fuel φ = true\n{cases}"
               f"  | _ + {period}, h => absurd h (by omega)\n")
    return "\n".join(out)


def runs(block: str) -> str:
    """The block turned to start at its first 1 and written in runs, as 1 0^8 1 0^10."""
    start = block.find("1")
    word = block[start:] + block[:start]
    return " ".join(bit if len(run) == 1 else f"{bit}^{len(run)}"
                    for bit, run in ((bit, list(group)) for bit, group in itertools.groupby(word)))


def listing(items: list[str]) -> str:
    """Items joined as in a sentence: a, b and c."""
    return items[0] if len(items) == 1 else ", ".join(items[:-1]) + " and " + items[-1]


def header(module: str, blocks: dict[str, int]) -> str:
    """The head of the module: imports, docstring, namespace."""
    names = listing([runs(block) for block in blocks])
    widths = listing([str(width) for width in blocks.values()])
    about = textwrap.fill(
        "[LocalPhases](LocalPhases.md) checks the finite game in the kernel one phase at a time, with the images of "
        "each phase computed on the tables of one block (`localCheck`), and `column_not_local_list` turns a list of "
        f"blocks whose phases all pass into exclusions. Here the checks run on the blocks {names}, which the game "
        f"excludes at {widths} cells and at no smaller width. The checks and their parameters come from "
        "`computations/local_phases.py`.", width=120)
    return f"""module

public import Rule30Open.Columns.LocalPhases

/-!
# The game decided phase by phase on the tables of one block excludes {names}

{about}

* `w<block>_<φ>`: the check of phase `φ`, with its own numbers of images and rounds; `w<block>` gathers the phases.
* `blocksLocal`: the blocks, each as its least rotation, with the width of their checks.
* `column_not_blocksLocal`: no column of the orbit of a row with a leftmost 1 eventually repeats any of them, in any
  rotation. `center_not_blocksLocal`, `not_eventually_blocksLocal`: the same for the center column of the single cell,
  and in the kit's form `EventuallyWord`.

The natural-language argument is `{module}.md`, beside this file.
-/

@[expose] public section

-- Sequential elaboration: the kernel checks would otherwise run in parallel and stack their memory.
set_option Elab.async false

namespace Rule30Open

open Ruliology.CellularAutomata BitGame

open Rule30StripCertificateTable (wordOf)
"""


def footer(blocks: dict[str, int]) -> str:
    """The list of the blocks with their widths, the theorem that every entry has its checks, and the exclusions."""
    entries = [f"(({len(block)}, 0b{block}), {width})" for block, width in blocks.items()]
    alternatives = " | ".join(["rfl"] * len(blocks))
    names = "".join(f"  · exact w{block}\n" for block in blocks)
    return (f"/-- The blocks of this module, each as its least rotation `wordOf n bits`, with the width of its checks. "
            f"-/\ndef blocksLocal : List ((Nat × Nat) × Nat) := [\n{bit_game.wrap_items(entries)}\n\n"
            f"theorem blocksLocal_phases : ∀ e ∈ blocksLocal, ∀ φ, φ < e.1.1 → ∃ D rounds fuel,\n"
            f"    localCheck (wordOf e.1.1 e.1.2) e.2 D rounds fuel φ = true := by\n"
            f"  intro e he\n  simp only [blocksLocal, List.mem_cons, List.not_mem_nil, or_false] at he\n"
            f"  rcases he with {alternatives}\n{names}\n"
            f"theorem blocksLocal_pos : ∀ e ∈ blocksLocal, 1 ≤ e.2 ∧ 1 ≤ e.1.1 := by decide\n\n"
            f"/-- **No column repeats a block of `blocksLocal`**: in the orbit of a row with a leftmost 1, no column "
            f"reads the block\n`wordOf n bits` from any time `T` on, from any phase. -/\n"
            f"theorem column_not_blocksLocal (e : (Nat × Nat) × Nat) (he : e ∈ blocksLocal) (init : Int → Bool) "
            f"(m : Int)\n    (hm : init m = true) (hz : ∀ x : Int, x < m → init x = false) (k : Int) (T shift : Nat)\n"
            f"    (h : ∀ t : Nat, T ≤ t → evolve init t k = (wordOf e.1.1 e.1.2).getD ((t + shift) % e.1.1) false) : "
            f"False :=\n"
            f"  column_not_local_list blocksLocal blocksLocal_pos blocksLocal_phases e he init m hm hz k T shift h\n\n"
            f"/-- **The center column does not eventually repeat a block of `blocksLocal`**, from any time on and in "
            f"any\nrotation. -/\n"
            f"theorem center_not_blocksLocal (e : (Nat × Nat) × Nat) (he : e ∈ blocksLocal) (T shift : Nat)\n"
            f"    (h : ∀ t : Nat, T ≤ t → Rule30Prize.center t = (wordOf e.1.1 e.1.2).getD ((t + shift) % e.1.1) "
            f"false) :\n    False :=\n"
            f"  center_not_local_list blocksLocal blocksLocal_pos blocksLocal_phases e he T shift h\n\n"
            f"/-- The same in the kit's form `Rule30StripCertificates.EventuallyWord`. -/\n"
            f"theorem not_eventually_blocksLocal (e : (Nat × Nat) × Nat) (he : e ∈ blocksLocal) :\n"
            f"    ¬ Rule30StripCertificates.EventuallyWord (wordOf e.1.1 e.1.2) :=\n"
            f"  local_list_not_eventually blocksLocal blocksLocal_pos blocksLocal_phases e he\n\n"
            f"end Rule30Open")


def lean_module(module: str, blocks: dict[str, int], progress: bool = False) -> str:
    """The whole module: the head, the checks of every block, and the list with the exclusions."""
    parts = [header(module, blocks)]
    for block, width in tqdm(blocks.items(), desc="blocks", file=sys.stderr, disable=not progress):
        parts.append(lean_block(block, width, phase_parameters(block, width, progress)))
    parts.append(footer(blocks))
    return "\n".join(parts)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--lean", type=str, default="", help="print the module of this name for the blocks of BLOCKS")
    args = parser.parse_args()
    if args.lean:
        print(lean_module(args.lean, BLOCKS, progress=True))
        return
    for block, width in BLOCKS.items():
        assert least_rotation(block) == block
        least = game.least_width(block, width)
        print(f"{block} ({runs(block)}, period {len(block)}): least width of the game {least}, "
              f"bad pairs at width {width - 1}: {game.bad_pairs(block, width - 1)}")
        parameters = phase_parameters(block, width, progress=True)
        for phase, (steps, rounds, longest) in enumerate(parameters):
            print(f"  phase {phase:2d}: {steps:3d} images, {rounds} rounds, longest closure {longest}")
        print(f"  {sum(steps for steps, _, _ in parameters)} images in all, {sum(r > 0 for _, r, _ in parameters)} "
              f"phases with rounds, the most images {max(steps for steps, _, _ in parameters)}")


if __name__ == "__main__":
    main()
