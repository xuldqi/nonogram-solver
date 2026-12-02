# Nonogram Solver — make.fun nonogram-solver-01-run-20261202

[![make.fun · nonogram-solver-01-run-20261202](https://make.fun/badge/nonogram-solver-01-run-20261202.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202?utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202)
[![make.fun · nonogram-solver-01-run-20261202/xuldqi/nonogram-solver](https://make.fun/badge/nonogram-solver-01-run-20261202/xuldqi/nonogram-solver.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202?utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202)
[![make.fun · nonogram-solver-01-run-20261202/xuldqi/nonogram-solver rank](https://make.fun/badge/nonogram-solver-01-run-20261202/xuldqi/nonogram-solver/rank.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202/leaderboard?utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202)
[![make.fun · nonogram-solver-01-run-20261202/xuldqi/nonogram-solver reward](https://make.fun/badge/nonogram-solver-01-run-20261202/xuldqi/nonogram-solver/reward.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202?utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202)

A nonogram solver written for the make.fun bounty
[Build the best nonogram solver, 2 December 2026](https://make.fun/bounty/nonogram-solver-01-run-20261202)
($150 pool, top 50 share; entries open 2026-12-02 12:00 UTC, close 2026-12-04 12:00 UTC).

## How it works

`main.ts` (Node 22, no dependencies, no install step) reads every
`$MAKEFUN_INPUT_DIR/<id>/puzzle.txt` and writes
`$MAKEFUN_OUTPUT_DIR/<id>/solution.txt`:

1. **Exact line solving** — each row/column is solved exactly by a
   forward/backward DP over its block clues (every placement consistent
   with the known cells is weighed; cells all placements agree on are
   set), propagated to a fixed point with dirty-line queues.
2. **Probing at the root** — every unknown cell is tried both ways; a
   value that contradicts is ruled out, cells both trials agree on are set.
3. **Depth-first search** — branching on the first unknown cell of the
   line (row or column) with the fewest unknown cells, filled first, with
   propagation at every node. Propagation in a search node starts from the
   branch cell's row and column only, so a node costs a small cascade
   instead of a full-grid re-solve.

All budgets are counted in work (line solves / search nodes), never in
wall-clock time, so two runs on the same set produce byte-identical
output. If a puzzle is not solved within its work budget, the partial
grid is written with unknown cells as `.` (valid format, 0 points for
that puzzle, the entry still passes the format gate).

## Local test (practice set, kit's own scorer)

```
MAKEFUN_INPUT_DIR=<kit>/practice/input MAKEFUN_OUTPUT_DIR=out node main.ts
MAKEFUN_OUTPUT_DIR=out MAKEFUN_REFERENCE_DIR=<kit>/practice/reference \
  MAKEFUN_SCORES_DIR=scores node <kit>/program/scorer/score.ts
```

Practice set: 10 puzzles (2× 15–25, 2× 20–30, 2× 40–50, 4× 60–70).

- House baseline (line-guess 1.0.0): **200,000** (solves i001, i003 only).
- This solver: **600,000** (solves i001–i006; the four 60–70 puzzles
  exceed the search budget — see below). Whole practice set runs in
  ~17 s on this machine (60 s wall budget, 1 CPU); two runs produce
  byte-identical outputs (verified with `diff -r`).

## Known limitation

The four 60–70 puzzles are random planted grids at ~0.5 density whose
lines are individually very loose (every line has >100,000 consistent
placements; line solving alone determines almost nothing — e.g. i007
keeps 4,024 of 4,026 cells unknown). Cell-branching search does not
converge on them within a 60 s wall budget, so they are left at 0 points
on the practice set. The scored set is drawn the same way, so the same
four tiers are expected to behave the same. A stronger search (line
placement branching or probing-guided branching) would be needed to
take those 400,000 points; that work is not in this build.

## License

MIT — see `LICENSE` (the kit starter's license, unchanged).
