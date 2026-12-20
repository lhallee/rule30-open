# Tests

`python -m pytest` runs on your machine, on a CPU, not in continuous integration. The limit for the whole suite is
one minute, serially, with no worker processes. Each computation in `computations/` keeps a test against an
independent check (a second implementation, a known sequence, a direct run with `step`, or a number its entry quotes),
on small cases; the large runs belong to the reproduce commands of the entries.

## Layout

Each file `test_<module>.py` tests `computations/<module>.py`, and a test's own reference implementations (its own
`center_column`, its own runs with `step`) stay in its file as independent checks. `references.py` holds the plain
reference code that several test files import: the repository root, the core of 0001, the reader of packed Lean fields,
the reader of the kit's ether lists and the least depth of the kit's family checked column by column. `conftest.py`
holds the settings and the fixtures that several files share.

## How the suite stays fast

- **One entry stands for a module.** The Lean kernel checks every trap table (`WTrap.check`), so a test need not rebuild
  every trap of a module and compare it with its Lean file. A test builds a sample of the entries of a module (every
  fifth, every tenth, the first), checks each with `is_lock`, `trap_reach`, `apart_closed` and a direct run with `step`,
  and then restricts the generator (`lean_extra`, `lean_pairs`, `lean_apart_traps`, ...) to one entry by patching its
  list of entries with `monkeypatch` and checks that the text it writes is text of the module's file. The generator is
  exercised, the file is not regenerated. The gap modules work the same way: `lean_ten_gap` and `lean_gap` take a tuple
  of phases, the test generates one phase and reads every entry of the other phases from the Lean file, and
  `test_bit_blocks` builds the last block of each module. `test_local_phases` reads the images and rounds of every phase
  from BitBlocksLocal.lean, prints the checks from them with `lean_block`, checks with `reach_at` that at each phase of
  $1\,0^8\,1\,0^{15}$ the images show one value of the left column exactly when the module gives the phase no rounds,
  and runs `phase_parameters` only on games of 6 to 8 cells: its `test_sparse_local` reads the blocks and widths of
  SparseLocalA to SparseLocalI, confirms each width with `game.bad_pairs`, and prints with `phase_parameters` the checks
  of SparseLocalI, whose two blocks need 7 and 8 cells. `test_sparse_remaining.py` compares the C game of
  `game_components.c` with `game.py` on six small blocks. `test_center_rung.py` runs the generator of CenterRung18 on a
  certificate of apex 2,048 against rows stepped one at a time, and prints the level-18 module from the literals in its
  own file instead of recomputing the cone. `test_rung_witnesses.py` checks `center_cells.c` on short columns.
  `test_few_black_left.py` prints the certificate of one phase of FewBlack0001 and the block $001$ of
  FewBlackLatchBlocks and checks that the text is in the modules, and compares the trees of the C program with Python's
  only up to 3 black cells.
  `test_pair_density.py` fills the templates of QuadWhiteDensity and PairStability with the tables it computes and
  checks that each definition and statement it prints is text of the module's file, without comparing whole modules.
  `test_pair_extensions.py` compares the lengths of the level-by-level search with the breadth-first search of
  `pair_density_extension.c` at the periods 9, 18 and 27 only, and checks the four strips of PairLongExtensions with
  the Rule 30 step and the file against the text printed from its own masks.
- **Small games.** Games of at most 16 cells, one or two blocks per module, short runs. The claims at 20 and 22 cells
  have a small analog that runs the same function (the natural trap of 0001111110011 at 17 cells for the walls and the
  unreached nodes) and are left to the entries' reproduce commands.
- **One BLAS thread.** `tests/conftest.py` sets `OPENBLAS_NUM_THREADS`, `OMP_NUM_THREADS` and `MKL_NUM_THREADS` to 1
  before numpy loads. The eigenvalues of a matrix of 700 rows took 8 s with four BLAS threads on a machine with one busy
  core and take 0.45 s with one; the results are those of the same LAPACK routines.
- **Shared objects.** `coverage.module_blocks`, `coverage.trap_blocks`, `lock_chain.tables`, `carried`, `carried_word`,
  `extra_tables`, `census_tables`, `gap_entries`, `reach_nodes`, `game.kit_blocks`, `game.game_ranks`,
  `game.game_moves`, `coin_lock.certificate`, `defect_potential.closed_strips`, `absorption.family_terms`,
  `absorption.kit_wall`, `locks.back_table`, `locks.locked_nodes`, `locks.mixed_nodes`, `game.bad_pairs`,
  `period_three.trap_keys`, `tail_census.closed_strips`, `lock_certificate.jen_sets`, `lock_chain.t001_states`,
  `wall_segments.necklaces`, `sheaf_sections.linear_limit`, `skeleton_onset.cones` and `narrow_traps.n111` keep their
  results for the arguments asked again, as read-only arrays or tuples (a caller that may change a list gets its own
  copy), with a cap on count and bytes where the results are large (`locks.KEPT_BYTES`, `lock_chain.REACHED_BYTES`); the
  certificates of the coin finding are module-scoped fixtures, and `test_class_certificate.py` builds each certificate
  once and changes copies of it (`dataclasses.replace`) in `test_rejects`. A module fixture in `conftest.py`,
  `certificate`, the core certificate of 0001 at width 16, serves `test_lock_certificate.py` and `test_absorption.py`.
  Two session fixtures in `conftest.py` serve several files: `center_rows`, the first 65,536 digits of the center column
  and the rows at 16,384, 32,768 and 49,152 steps, stepped one row at a time (for `test_long_window`, `test_wide_window`
  and the long window of `test_lean_statements.py`), and `deep_diagonals`, the stream of `settled_slope` to depth 10,000
  over 15,600 steps (for `test_settled_slope.py`, `test_front_walker.py`, `test_onset_heuristics.py` and
  `test_settled_words.py`). No test calls `lock_chain.block_traps` (about 570 s for its 1,648 traps) or builds every
  trap.
- **Reverse search and vectorized stepping.** `locks.back_closure` runs a breadth-first search on the reversed graph
  (`locks.reverse_graph`), `locks.back_search` sorts a small frontier instead of scanning the game, and
  `locks.predecessors` reads 11 cells at a time from a table. `locks.locked_search` skips the second search of a phase
  when the first adds no node and stops once every node is mixed; `locks.locked_nodes` leaves out the search for the
  nodes that reach a locked one when the caller needs only the locked ones. `bit_game.phase_rounds` closes each round
  with `back_closure`, `coin_lock.entry_paths` relaxes only the windows whose successor changed after a first full sweep
  (the same distances and first values, in the same order of updates), `lock_chain.carried_block` reads a carried block
  from the chain without building its trap, and `cyclic_words.least_period` finds the first return of the word in its
  square. `rule30.distinct` (sort and compare neighbors) takes the place of `np.unique`, whose hash path is ten times
  slower on these arrays in numpy 2.5. `game.game_graph` takes its moves from `game.game_moves`, `lock_word.unreachable`
  and `gate_census.gap_states` are backward searches, and `game.necklaces` marks necklaces with integer rotations.
  `coin_lock` iterates on the windows outside the certificate only, `absorption.family_depth` tests every alignment at
  once, `tail_census.ring_backgrounds` steps each ring state once (`orbit_entry`), `space_time_periodic.cycles` stops
  squaring once the image stops shrinking, and `right_half.column_one` and `slip_geometry.column_one` cut the row to the
  light cone. `locks.reverse_graph` sorts one 64-bit key in place of `np.lexsort`, `lock_chain.trap_nodes` fills its
  array in place rather than calling `np.tile`, `held_shift.replicate` and `k_structure.rat_cells` double the copies
  of a word at each step rather than shifting one copy at a time, `held_map.first_failures` steps only the halves
  still alive, `sheaf_sections.linear_step` labels its classes by
  propagating the least label (the partition is put in canonical form after), `game.moves` computes each step array
  once, and `coupled` builds its long columns as strings of digits read as one integer at the end, in place of shifting
  a growing integer at each step. Their results are unchanged, and the tests that check them against forward searches,
  direct runs with `step` and the quoted counts still pass; `test_entry_paths_against_full_sweeps` checks `entry_paths`
  against the sweep over every window and `distinct` against `np.unique`, and `test_carried_blocks` checks
  `carried_block` against the block of `carried`.
- **Compiled once.** `c_programs.compiled` keeps the compiled C searches in a folder of the temporary directory that
  only the user can write, under a hash of the source, the compiler, the flags and the machine, so a later run reuses
  them, and every module that compiles a C program on first use goes through it (the list is in
  [computations/README.md](../computations/README.md#c-programs));
  `class_certificate.step` keeps the moves that `check` asks twice.
- **Small cases for the western and white-start programs.** `test_western_phases.py` runs `western_phases.c` against a
  direct Python version of the kit's western phase test, which tries every western word with rows stepped by `step`,
  on strips of 1 to 3 cells at depths 5 to 7, and against the kit's own table; `test_western_joint.py` checks the
  pairs that `western_joint.c` keeps against `western_phases.c` on every pair of phases of nine blocks at strips of 3
  to 12 cells, that strips of 11 to 14 cells agree at depth 11, and the two separations at 13 cells;
  `test_western_returns.py` checks the cells that `western_cells.c` writes for the first 400 times against rows
  stepped with `step`, the waits and the latest coprime returns against searches over pairs on random words of three
  bits, the continuing pairs over 300 times, and the returns after one step on rows with planted segments;
  `test_white_start.py` checks the first failed black-phase check of every primitive word of length 1 to 11 against
  the left half stepped in Python.
- **Tests that run many rows at once.** The brute-force checks in the tests (`test_ring_orbits`, `test_ten_coin`,
  `test_natural_coin`, `test_cut_entries`, the direct runs of `test_ether_descent.py` and `test_run_mechanism.py`, and
  `driven_rows_many` for `test_core_persists_after_entry`, the rings of `test_space_time_periodic`, the right halves of
  `test_small_halves` and `test_game`, the independent count of `test_lock_avoid_growth`, the forward reach of
  `test_locks`) step every state together as numpy arrays or integer rows, cut to the light cone, and stop at the first
  difference; `driven_rows_many` is itself checked against `right_half.driven_row` in `test_driven_spacetime`. The plain
  recursions of `test_gap_traps.py` and `test_three_runs.py` step each state's moves cell by cell once and reuse them.
- **Independent checks that do not repeat work.** The brute-force minimum of `test_restricted_models.py` reads its
  parents and choices from tables built once, `test_cone_screening.py` extends shared prefixes of its trajectories,
  `test_apart_closed` steps rows as integers and keeps their successors, and `natural_inside` cuts its row to the
  light cone.
- **A frozen heap.** `conftest.py` calls `gc.freeze()` once collection ends, so the garbage collector does not walk the
  objects of the imports at each of its passes.
- **No plugins that the suite does not use.** `pyproject.toml` switches off pytest plugins of the global environment
  (`addopts`), which took about 20 s to load.

A test is never expected to fail or deselected to meet the limit, and a test is skipped only when an optional extra is
missing: one test of `test_late_onset.py` without the `sat` extra, and the tests of `test_persistence.py` without the
`topology` extra.

## What the reproduce commands cover

These checks ran inside the earlier tests at their full size and now run only by the command of the entry that owns
them (the command is in `computations/README.md`):

| Dropped from the suite | Command that keeps it (`python -m computations.lock_chain ...` unless noted) |
|---|---|
| Every trap of a module compared with its Lean file | `--lean-census`, `--lean-census-large`, `--lean-long-large`, `--lean-extra`, `--lean-long`, `--lean-large`, `--lean-missed`, `--lean-pairs`, `--lean-wall-natural`, `--lean-fifteen`, `--lean-trap-sets`, `--lean-apart-traps`, `--lean-wide-walls`, `--lean-wide-census` |
| Games of 20 and 22 cells, wide reach of the carried traps | `--wide-reach`, `--wide-reach-carried` |
| Own locks of 20 and 22 cells, the census of apart traps | `--own-census`, `--census-apart`, `--apart-census` |
| The search over cell counts 16 to 64 of the white half under 001 | `--white` |
| Chain families with the full scan of seeds | `--short`, `--chain-family` |
| Scans of 10,000 and 20,000 steps in `halves_apart` for the split walls (three halves of 000000101101 in its second trap) | `--halves-apart` |
| The survey of the game at periods 9 and 10 | `python -m computations.game --max-period 10 --workers 2` |
| Rings of 12 to 16 cells, backgrounds of period 12 and `witnesses(12)` | `python -m computations.space_time_periodic --witnesses`, `--table` |
| The walls the backgrounds seed at 16 cells | `python -m computations.space_time_periodic 8,9,10,11,12,13 --walls 16` |
| Width 16 expected entry times and decay factor of the coin finding | `python -m computations.coin_lock 0001 0011 0111 --widths 14 16 18` |
| The census at 12 cells (latest entries 544, 980, 416) | `python -m computations.absorption census --cells 12 --steps 1200` |
| Entry of half 2 into `t001` at step 35,536 | `python -m computations.period_three --trap --cells 10 --steps 400000` |
| Row counts of A New Kind of Science at periods 9 and 10 | `python -m computations.space_time_periodic 1,2,3,4,5,6,7,8,9,10 --counts` |
| The second Lean block of `BitPhases` | `python -m computations.bit_game --phases 17,18`; the kernel checks every block |
| Every phase of TenGap and WallGaps generated and compared with its Lean file | `--lean-ten-gap`, `--lean-wall-gaps` |
| The large natural trap of 61,857 states | `--lean-large` |
| The second nine wall with the cap of 100,000 states | `--natural 2,3,5,6,7,9 --steps 20000` |
| Universal words of 0001 and 0011 at width 16 | `python -m computations.coin_lock 0001 0011 0111 --widths 14 16 18` |
| Backgrounds of period 11 and the walls of period 10 at 13 cells | `python -m computations.space_time_periodic 1,2,3,4,5,6,7,8,9,10,11,12,13,14 --table`, `python -m computations.space_time_periodic 10 --walls 13` |
| The held map tree of 0001 to support 80 | `python -m computations.held_map 80 --word 0001 --tree check` |
| Slow halves of 0001 and 0011 at 12 cells | `python -m computations.slow_halves 0001 0011 0111 --beam 512 --start 12 --stop 64 --steps 8000` |
| All three certificates of PeriodFourCertificate as Lean text | `python -m computations.lock_certificate --lean` |
| The lock census of period 6 modulo 12 at 13 cells | `python -m computations.locks --periods 6 --census 13 --repeat 2 --wide` |

## Measured

On Linux, with a C compiler and without the `topology` and `sat` extras, `python -m pytest` collected 1017 tests in one
file per module on December 20, 2026: the 2 tests that need `ripser` and `pysat` were skipped and the other 1015 passed.
Serially, on a machine with four cores and no other job, two runs took 57 and 48 s of wall time, the second 48.0 s of
processor time; with 1016 tests a run took 56 s of wall time and 55.9 s of processor time; with 1004 tests, on the idle
machine at a load average under 0.5, a run took 45 s of wall time and 44.3 s of processor time. With 962 tests, on the
same machine shared with other jobs at load averages of 4 to 6, runs took 51 to 65 s of wall time, and one of 53.6 s
took 52.8 s of processor time. The timings in the rest of this section, except in its last paragraph, were measured
earlier, when the tests of the computations were one file, `test_computations.py`. With 824 tests, in an environment
without `pysat` and `ripser`, where the 2 tests that need them were skipped, the suite took 47 s of wall time. Serially
on an idle machine with four cores the 737 tests it had before took about 38 s of wall time. With 647 tests, on one core
of a machine with four at a load average of 2 to 3, it took 45 to 49 s of wall time; the per-test durations sum to 43 to
46 s, and collection and imports take the other 2 to 3 s, of which importing `ripser` and `sklearn` for
`test_persistence.py` is about 0.9 s. The spread between runs is the machine's, which runs one fixed computation in
anywhere from 0.47 to 1.1 s.

The slowest tests, in seconds (call only, the least over two runs of that command): `test_reach_wide_carried` 1.0,
`test_period_rate` 0.9, `test_trap_pairs` 0.8, `test_census_traps` 0.8, `test_lock_avoid_growth` 0.8,
`test_class_blocks_wide.py::test_certificate_checks` 0.7, `test_mixed_nodes` 0.6, `test_long_window` 0.6 (and 0.4 for
the setup of the shared fixture `center_rows`), `test_game_survey` 0.6, `test_cut_entries` 0.6 and `test_unreached`
0.5. About 20 to 30 further tests take 0.3 to 0.5 s each, and about 460 take under 0.1 s, about 9.5 s together.

What is left is the work the checks need, not repeated work. `test_period_rate` and `test_lock_avoid_growth` run
`coin_lock.power_bound` to the tolerance 1e-12 because their assertions compare rates to six digits;
`test_long_window` runs `long_window.simulate` over the 65,536 steps that `LongWindow` states; `test_trap_pairs`,
`test_mixed_nodes`, `test_census_traps` and `test_reach_wide_carried` build games of 16 cells and their locked nodes,
one breadth-first search of about 30 ms per value and white phase; `test_game_survey` starts two worker processes,
which is what it tests. What does not help: `gap_entries` vectorized over all halves with `absorption.step_rows` gives
the same entries but runs three times slower than the loop over integers; reusing buffers, 32-bit indices or a sparse
matrix product in `power_bound`, and other thresholds for Python's garbage collector, save nothing measurable;
`np.take` in place of indexing in the run of a lock word saves under 0.1 s; skipping the second search of
`locks.mixed_nodes` when the first adds nothing, as `locked_search` does, saves nothing, because `back_search` from a
seed of one phase is cheap; a breadth-first search over a numpy frontier, or one that carries a bit mask of sources,
in place of `back_search`, is slower on games of 16 cells; reading `locks.predecessors` from a wider table saves about
a tenth of its time; and `long_window.simulate` on shifted rows in place of its loop saves under a tenth. Getting under
44 s would take smaller samples in the tests of 0.4 s and more, or running the suite on worker processes with
pytest-xdist, which this file's rule of no worker processes excludes.

Every test in this folder counts toward the limit. In one of the runs of December 19, of 53 s at a load average of about
4.5, these calls took over 0.5 s, in seconds: `test_column_curves.py::test_radius_one_criterion` 0.98,
`test_edge_tree.py::test_whole_trees_against_python` 0.96, `test_block_algebra.py::test_simple_divisors_separate_rule90`
0.87, `test_catalog.py::test_repository` 0.85, `test_entry001.py::test_census_against_quoted_counts` 0.84,
`test_column_curves.py::test_radius_two_criterion` 0.76, `test_edge_tree.py::test_levels_on_several_limbs` 0.76,
`test_column_curves.py::test_certificates` 0.73, `test_lock_word.py::test_lock_avoid_growth` 0.72,
`test_local_phases.py::test_phase_parameters` 0.71, `test_coin_lock.py::test_period_rate` 0.69,
`test_source_energy.py::test_cyclotomic_and_gauss_periods` 0.62, `test_gap_mass.py::test_tree_counts` 0.60 and
`test_game.py::test_game_survey` 0.55. The setups of the shared fixtures `deep_diagonals` and `center_rows` took 0.36
and 0.32 s.
