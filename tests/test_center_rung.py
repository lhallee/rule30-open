"""Tests of computations.center_rung: the packed rows and windows of a small light cone against rows stepped with `step`
from their own seed, the literals of a small certificate read back by a parser of this file, the center cells that
`--cells` prints for a small level, and the level-18 module `CenterRung18.lean` as the generator prints it from the
literals of that file."""

from __future__ import annotations

import re

from computations import center_rung
from computations.rule30 import step
from tests.references import ROOT


APEX, BUDGET, CHUNK, READS = 2048, 200_000, 256, [512, 1024]
MODULE = ROOT / "Rule30Open" / "Complexity" / "CenterRung18.lean"


def stepped_rows(apex: int) -> list[int]:
    """The rows 0 .. apex of the single black cell as integers with the seed at bit apex (cell j at bit apex + j), each
    stepped from the one before with `step`."""
    rows = [1 << apex]
    for _ in range(apex):
        rows.append(step(rows[-1]))
    return rows


def packed(row: int, apex: int, lo: int, width: int) -> int:
    """The cells lo .. lo + width - 1 of a stepped row, cell lo + b at bit b."""
    return (row >> (apex + lo)) & ((1 << width) - 1)


def read_literal(text: str) -> int:
    """The natural number of a Lean literal written as hexadecimal pieces joined by `|||` and `<<<`."""
    value = 0
    for piece in text.split("|||"):
        piece = piece.strip()
        match = re.fullmatch(r"\((0x[0-9a-f]+) <<< (\d+)\)", piece)
        value |= int(match.group(1), 16) << int(match.group(2)) if match else int(piece, 16)
    return value


def module_literals(text: str) -> dict[str, int]:
    """The literals `R<s>` and `V<u>` of a printed module, by name."""
    return {name: read_literal(body) for name, body in re.findall(r"def ([RV]\d+) : Nat :=\n((?:    .*\n)+?)(?=/--|\n)",
                                                                  text)}


def test_cone_literals_against_stepped_rows() -> None:
    """Every checkpoint of a small cone: the whole row -s .. s and the window -(apex - u) .. apex - u."""
    rows, windows = center_rung.schedule(APEX, BUDGET, READS)
    assert len(rows) > 4 and len(windows) > 4 and set(READS) <= set(rows)
    packed_rows, packed_windows = center_rung.cone_literals(APEX, rows, windows)
    reference = stepped_rows(APEX)
    for s in rows:
        assert packed_rows[s] == packed(reference[s], APEX, -s, 2 * s + 1)
    for u in windows:
        assert packed_windows[u] == packed(reference[u], APEX, -(APEX - u), 2 * (APEX - u) + 1)


def test_small_certificate_text() -> None:
    """The literals of a small certificate read back to the stepped rows, one part per pair of checkpoints, and the
    center cells it states are those of the stepped rows."""
    text, cells, parts = center_rung.certificate_text("Small", APEX, BUDGET, CHUNK, READS)
    rows, windows = center_rung.schedule(APEX, BUDGET, READS)
    reference = stepped_rows(APEX)
    literals = module_literals(text + "\n")
    assert sorted(literals) == sorted([f"R{s}" for s in rows] + [f"V{u}" for u in windows[1:]])
    for s in rows:
        assert literals[f"R{s}"] == packed(reference[s], APEX, -s, 2 * s + 1)
    for u in windows[1:]:
        assert literals[f"V{u}"] == packed(reference[u], APEX, -(APEX - u), 2 * (APEX - u) + 1)
    assert parts == len(rows) + len(windows) - 2 == text.count("by decide +kernel")
    for t in READS + [APEX]:
        assert cells[t] == (reference[t] >> APEX) & 1
        assert f"theorem center_{t} : Rule30Prize.center {t} = {'true' if cells[t] else 'false'}" in text


def test_level_cells_small(monkeypatch) -> None:
    """`level_cells`, which `--cells` prints, on a small level: the center cells its certificate reads are those of
    the stepped rows."""
    monkeypatch.setitem(center_rung.LEVELS, 10, center_rung.Level(APEX, {9: 512}, BUDGET, CHUNK))
    cells = center_rung.level_cells(10)
    reference = stepped_rows(APEX)
    assert sorted(cells) == [512, 1024, APEX]
    for t, cell in cells.items():
        assert cell == (reference[t] >> APEX) & 1


def test_level_18_module(monkeypatch) -> None:
    """The generator prints `CenterRung18.lean` exactly when it is given the literals of that file: the schedule, the
    parts, the reads and the rung theorems are its own (the kernel checks the literals)."""
    text = MODULE.read_text()
    literals = module_literals(text)
    level = center_rung.LEVELS[18]
    rows, windows = center_rung.schedule(level.apex, level.budget, center_rung.reads_of(level))
    assert len(rows) + len(windows) - 2 == 22

    def from_file(apex: int, rows: list[int], windows: list[int],
                  progress: bool = False) -> tuple[dict[int, int], dict[int, int]]:
        return {s: literals[f"R{s}"] for s in rows}, {apex // 2: literals[f"R{apex // 2}"],
                                                      **{u: literals[f"V{u}"] for u in windows[1:]}}

    monkeypatch.setattr(center_rung, "cone_literals", from_file)
    assert center_rung.module_text(18) == text
    assert "Generated by `python -m computations.center_rung --lean 18`." in text
    assert "set_option Elab.async false" in text
