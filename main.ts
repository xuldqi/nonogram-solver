// Nonogram solver for make.fun nonogram-solver-01-run-20261202.
//
// Strategy (own implementation, no third-party code):
//   1. Exact line solving by forward/backward DP over each row/column,
//      propagated to a fixed point with dirty-line queues.
//   2. Probing at the root: every unknown cell tried both ways; a value
//      that contradicts is ruled out, cells both trials agree on are set.
//      Probing stops early when a pass determines almost nothing.
//   3. Depth-first search over the remaining unknowns, branching on the
//      first unknown cell of the line (row or column) with the fewest
//      unknown cells, filled first. Propagation at every node starts from
//      the branch cell's row and column only, so a node costs a small
//      cascade instead of a full-grid re-solve.
// All budgets are counted in work (line solves / search nodes), never in
// wall-clock time, so two runs on the same set produce byte-identical
// output. If a puzzle is not solved within its work budget, the partial
// grid is written with unknown cells as '.' (valid format, 0 points).
//
// Input:  $MAKEFUN_INPUT_DIR/<id>/puzzle.txt (default /input)
// Output: $MAKEFUN_OUTPUT_DIR/<id>/solution.txt (default /output)
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const UNKNOWN = 0;
const FILLED = 1;
const EMPTY = 2;

// Work budgets per puzzle (line solves / search nodes). Probing stops
// early on a pass that determines almost nothing (see probe()), so the
// loose 60–70 puzzles spend ~20k probe work instead of the cap. The whole
// practice set runs in ~17 s on this machine, inside the 60 s wall budget.
const PROBE_WORK_MAX = 150000; // line solves allowed per puzzle while probing
const DFS_WORK_PER_PUZZLE = 80000; // line solves allowed per puzzle while searching
const DFS_NODES_MAX = 100000; // search nodes allowed per puzzle

function readPuzzle(text) {
  const lines = text.trim().split('\n');
  const [width, height] = lines[0].split(' ').map(Number);
  const clue = (l) => (l.trim() === '0' ? [] : l.trim().split(/\s+/).map(Number));
  const rows = lines.slice(1, 1 + height).map(clue);
  const cols = lines.slice(1 + height, 1 + height + width).map(clue);
  return { width, height, rows, cols };
}

function gridText(puzzle, grid) {
  const out = [];
  for (let y = 0; y < puzzle.height; y++) {
    let row = '';
    for (let x = 0; x < puzzle.width; x++) row += grid[y * puzzle.width + x] === FILLED ? '#' : '.';
    out.push(row);
  }
  return out.join('\n') + '\n';
}

function verify(puzzle, grid) {
  const { width: W, height: H, rows, cols } = puzzle;
  const clueOf = (cells) => {
    const out = [];
    let run = 0;
    for (const c of cells) {
      if (c === FILLED) run++;
      else if (run > 0) {
        out.push(run);
        run = 0;
      }
    }
    if (run > 0) out.push(run);
    return out;
  };
  const same = (a, b) => a.length === b.length && a.every((v, i) => v === b[i]);
  for (let y = 0; y < H; y++) if (!same(clueOf(grid.subarray(y * W, (y + 1) * W)), rows[y])) return false;
  for (let x = 0; x < W; x++) {
    const col = [];
    for (let y = 0; y < H; y++) col.push(grid[y * W + x]);
    if (!same(clueOf(col), cols[x])) return false;
  }
  return true;
}

class Solver {
  constructor(puzzle) {
    this.p = puzzle;
    const { width: W, height: H, rows, cols } = puzzle;
    this.W = W;
    this.H = H;
    this.maxLen = Math.max(W, H);
    this.maxK = 0;
    for (const c of [...rows, ...cols]) if (c.length > this.maxK) this.maxK = c.length;
    // Scratch buffers for solveLine, reused across calls (single-threaded).
    const L = this.maxLen;
    const K = this.maxK;
    this.emptyPref = new Int32Array(L + 1);
    this.filledPref = new Int32Array(L + 1);
    this.fwd = new Uint8Array((K + 1) * (L + 1));
    this.bwd = new Uint8Array((K + 1) * (L + 2));
    this.canEmpty = new Uint8Array(L);
    this.fillMark = new Int32Array(L + 1);
    this.rowBuf = new Int8Array(W);
    this.rowOut = new Int8Array(W);
    this.colBuf = new Int8Array(H);
    this.colOut = new Int8Array(H);
    this.work = 0; // line solves spent
    this.nodes = 0; // search nodes spent
  }

  // Solve one line exactly: `line` (length L, values UNKNOWN/FILLED/EMPTY)
  // against `clue`; write the cells every consistent placement agrees on
  // into `out`. Returns false on contradiction.
  solveLine(line, clue, out) {
    const L = line.length;
    const k = clue.length;
    const { emptyPref, filledPref, fwd, bwd, canEmpty, fillMark } = this;
    for (let i = 0; i < L; i++) {
      emptyPref[i + 1] = emptyPref[i] + (line[i] === EMPTY ? 1 : 0);
      filledPref[i + 1] = filledPref[i] + (line[i] === FILLED ? 1 : 0);
    }
    const noEmpty = (a, b) => emptyPref[b] - emptyPref[a] === 0;
    const noFilled = (a, b) => filledPref[b] - filledPref[a] === 0;
    const W1 = L + 1;
    const W2 = L + 2;
    // The DP reads boundary cells (fwd[j][0], bwd[j][L]) the loops never
    // write; the scratch buffers are reused across calls, so those cells
    // must be zeroed here or stale data from an earlier line leaks in.
    fwd.fill(0, 0, (k + 1) * W1);
    bwd.fill(0, 0, (k + 1) * W2);
    for (let i = 0; i <= L; i++) fwd[i] = noFilled(0, i) ? 1 : 0;
    for (let j = 1; j <= k; j++) {
      const len = clue[j - 1];
      const base = j * W1;
      const prev = (j - 1) * W1;
      for (let i = 1; i <= L; i++) {
        let ok = fwd[base + i - 1] === 1 && line[i - 1] !== FILLED;
        const s = i - len;
        if (!ok && s >= 0 && noEmpty(s, i)) {
          if (j === 1) ok = fwd[s] === 1;
          else ok = s >= 1 && line[s - 1] !== FILLED && fwd[prev + s - 1] === 1;
        }
        fwd[base + i] = ok ? 1 : 0;
      }
    }
    if (fwd[k * W1 + L] !== 1) return false;
    for (let i = 0; i <= L; i++) bwd[k * W2 + i] = noFilled(i, L) ? 1 : 0;
    for (let j = k - 1; j >= 0; j--) {
      const len = clue[j];
      const base = j * W2;
      const next = (j + 1) * W2;
      for (let i = L - 1; i >= 0; i--) {
        let ok = line[i] !== FILLED && bwd[base + i + 1] === 1;
        const e = i + len;
        if (!ok && e <= L && noEmpty(i, e)) {
          if (j === k - 1) ok = bwd[k * W2 + e] === 1;
          else ok = e < L && line[e] !== FILLED && bwd[next + e + 1] === 1;
        }
        bwd[base + i] = ok ? 1 : 0;
      }
    }
    for (let c = 0; c < L; c++) canEmpty[c] = 0;
    for (let c = 0; c < L; c++) {
      if (line[c] === FILLED) continue;
      for (let j = 0; j <= k; j++) {
        if (fwd[j * W1 + c] === 1 && bwd[j * W2 + c + 1] === 1) {
          canEmpty[c] = 1;
          break;
        }
      }
    }
    for (let i = 0; i <= L; i++) fillMark[i] = 0;
    for (let j = 0; j < k; j++) {
      const len = clue[j];
      for (let s = 0; s + len <= L; s++) {
        if (!noEmpty(s, s + len)) continue;
        const left = j === 0 ? fwd[s] === 1 : s >= 1 && line[s - 1] !== FILLED && fwd[j * W1 + s - 1] === 1;
        if (!left) continue;
        const e = s + len;
        const right =
          j === k - 1 ? bwd[k * W2 + e] === 1 : e < L && line[e] !== FILLED && bwd[(j + 1) * W2 + e + 1] === 1;
        if (!right) continue;
        fillMark[s]++;
        fillMark[e]--;
      }
    }
    let run = 0;
    for (let c = 0; c < L; c++) {
      run += fillMark[c];
      const f = run > 0;
      const e = canEmpty[c] === 1;
      if (!f && !e) return false;
      out[c] = f && e ? UNKNOWN : f ? FILLED : EMPTY;
    }
    return true;
  }

  // Propagate to a fixed point on `grid` (in place), starting from the
  // dirty lines given. Returns 'solved' | 'stuck' | 'contradiction' |
  // 'over-budget'. `budget` counts line solves; exceeding it is 'stuck'
  // for determinism (never a clock cut-off).
  propagate(grid, budget, dirtyRows, dirtyCols) {
    const { p, W, H } = this;
    const rowDirty = dirtyRows ?? new Uint8Array(H).fill(1);
    const colDirty = dirtyCols ?? new Uint8Array(W).fill(1);
    for (let more = true; more; ) {
      more = false;
      for (let y = 0; y < H; y++) {
        if (!rowDirty[y]) continue;
        rowDirty[y] = 0;
        let unknown = 0;
        for (let x = 0; x < W; x++) {
          this.rowBuf[x] = grid[y * W + x];
          if (this.rowBuf[x] === UNKNOWN) unknown++;
        }
        if (unknown === 0) {
          // Fully known line: verify its clue at once, so a contradiction
          // from a branch assignment is caught here, not at the end.
          let run = 0;
          let bi = 0;
          let ok = true;
          for (let x = 0; x <= W; x++) {
            const filled = x < W && this.rowBuf[x] === FILLED;
            if (filled) run++;
            else if (run > 0) {
              if (bi >= p.rows[y].length || p.rows[y][bi] !== run) {
                ok = false;
                break;
              }
              bi++;
              run = 0;
            }
          }
          if (!ok || bi !== p.rows[y].length) return 'contradiction';
          continue;
        }
        if (++this.work > budget) return 'over-budget';
        if (!this.solveLine(this.rowBuf, p.rows[y], this.rowOut)) return 'contradiction';
        for (let x = 0; x < W; x++) {
          if (this.rowOut[x] !== this.rowBuf[x]) {
            grid[y * W + x] = this.rowOut[x];
            colDirty[x] = 1;
            more = true;
          }
        }
      }
      for (let x = 0; x < W; x++) {
        if (!colDirty[x]) continue;
        colDirty[x] = 0;
        let unknown = 0;
        for (let y = 0; y < H; y++) {
          this.colBuf[y] = grid[y * W + x];
          if (this.colBuf[y] === UNKNOWN) unknown++;
        }
        if (unknown === 0) {
          let run = 0;
          let bi = 0;
          let ok = true;
          for (let y = 0; y <= H; y++) {
            const filled = y < H && this.colBuf[y] === FILLED;
            if (filled) run++;
            else if (run > 0) {
              if (bi >= p.cols[x].length || p.cols[x][bi] !== run) {
                ok = false;
                break;
              }
              bi++;
              run = 0;
            }
          }
          if (!ok || bi !== p.cols[x].length) return 'contradiction';
          continue;
        }
        if (++this.work > budget) return 'over-budget';
        if (!this.solveLine(this.colBuf, p.cols[x], this.colOut)) return 'contradiction';
        for (let y = 0; y < H; y++) {
          if (this.colOut[y] !== this.colBuf[y]) {
            grid[y * W + x] = this.colOut[y];
            rowDirty[y] = 1;
            more = true;
          }
        }
      }
    }
    for (let i = 0; i < grid.length; i++) if (grid[i] === UNKNOWN) return 'stuck';
    return verify(p, grid) ? 'solved' : 'contradiction';
  }

  unknowns(grid) {
    let n = 0;
    for (let i = 0; i < grid.length; i++) if (grid[i] === UNKNOWN) n++;
    return n;
  }

  // One trial: copy `grid`, set `cell` to `value`, propagate from that
  // cell's row/column only. Returns {status, grid}.
  trial(grid, cell, value, budget) {
    const g = grid.slice();
    g[cell] = value;
    const dr = new Uint8Array(this.H);
    const dc = new Uint8Array(this.W);
    dr[(cell / this.W) | 0] = 1;
    dc[cell % this.W] = 1;
    const status = this.propagate(g, budget, dr, dc);
    return { status, grid: g };
  }

  // Probing at the root: try every unknown cell both ways. A value that
  // contradicts is ruled out; cells both trials agree on are set. Runs
  // pass by pass; a pass that determines almost nothing (<1% of the grid
  // and <10 cells) stops the probing — on puzzles whose lines are too
  // loose for trials to bite (the 60–70 tier), further passes only burn
  // the wall budget. Returns 'solved' | 'stuck' | 'contradiction' |
  // 'over-budget'.
  probe(grid, budget) {
    let status = this.propagate(grid, budget);
    if (status !== 'stuck') return status;
    const total = grid.length;
    const minYield = Math.max(10, Math.floor(total * 0.01));
    for (;;) {
      const u0 = this.unknowns(grid);
      let moved = false;
      for (let cell = 0; cell < grid.length; cell++) {
        if (grid[cell] !== UNKNOWN) continue;
        if (this.work > budget) return 'over-budget';
        const a = this.trial(grid, cell, FILLED, budget);
        if (a.status === 'solved') {
          grid.set(a.grid);
          return 'solved';
        }
        const b = this.trial(grid, cell, EMPTY, budget);
        if (b.status === 'solved') {
          grid.set(b.grid);
          return 'solved';
        }
        if (this.work > budget) return 'over-budget';
        if (a.status === 'contradiction' && b.status === 'contradiction') return 'contradiction';
        let changed = false;
        if (a.status === 'contradiction') {
          grid.set(b.grid);
          changed = true;
        } else if (b.status === 'contradiction') {
          grid.set(a.grid);
          changed = true;
        } else {
          for (let i = 0; i < grid.length; i++) {
            if (grid[i] === UNKNOWN && a.grid[i] !== UNKNOWN && a.grid[i] === b.grid[i]) {
              grid[i] = a.grid[i];
              changed = true;
            }
          }
          if (changed) {
            const r = this.propagate(grid, budget);
            if (r !== 'stuck') return r;
          }
        }
        if (changed) moved = true;
      }
      if (!moved) return 'stuck';
      const r = this.propagate(grid, budget);
      if (r !== 'stuck') return r;
      if (u0 - this.unknowns(grid) < minYield) return 'stuck';
    }
  }

  branchCell(grid) {
    const { W, H } = this;
    let best = -1;
    let bestCount = Infinity;
    for (let y = 0; y < H; y++) {
      let n = 0;
      let first = -1;
      for (let x = 0; x < W; x++) {
        if (grid[y * W + x] === UNKNOWN) {
          n++;
          if (first < 0) first = y * W + x;
        }
      }
      if (n > 0 && n < bestCount) {
        bestCount = n;
        best = first;
      }
    }
    for (let x = 0; x < W; x++) {
      let n = 0;
      let first = -1;
      for (let y = 0; y < H; y++) {
        if (grid[y * W + x] === UNKNOWN) {
          n++;
          if (first < 0) first = y * W + x;
        }
      }
      if (n > 0 && n < bestCount) {
        bestCount = n;
        best = first;
      }
    }
    return best;
  }

  // Depth-first search. Returns a solved grid or null. Node and work
  // budgets keep the run deterministic and bounded. The grid handed in is
  // already at a fixed point except for the cell the caller just set, so
  // propagation starts from that cell's row and column only (dr/dc); the
  // root call passes null to propagate every line once. This makes a
  // search node cost a small cascade instead of a full-grid re-solve.
  dfs(grid, budget, dr, dc) {
    if (++this.nodes > DFS_NODES_MAX) return null;
    const status = this.propagate(grid, budget, dr, dc);
    if (status === 'solved') return grid;
    if (status !== 'stuck') return null;
    const cell = this.branchCell(grid);
    if (cell < 0) return null;
    const cy = (cell / this.W) | 0;
    const cx = cell % this.W;
    for (const v of [FILLED, EMPTY]) {
      const g = grid.slice();
      g[cell] = v;
      const dr2 = new Uint8Array(this.H);
      const dc2 = new Uint8Array(this.W);
      dr2[cy] = 1;
      dc2[cx] = 1;
      const r = this.dfs(g, budget, dr2, dc2);
      if (r) return r;
      if (this.work > budget || this.nodes > DFS_NODES_MAX) return null;
    }
    return null;
  }

  solve() {
    const { p } = this;
    const grid = new Int8Array(p.width * p.height);
    const probeCap = this.work + PROBE_WORK_MAX;
    const r = this.probe(grid, probeCap);
    if (r === 'solved') return { grid, solved: true, work: this.work, nodes: this.nodes };
    this.nodes = 0;
    const dfsCap = this.work + DFS_WORK_PER_PUZZLE;
    const solved = this.dfs(grid, dfsCap, null, null);
    if (solved) return { grid: solved, solved: true, work: this.work, nodes: this.nodes };
    return { grid, solved: false, work: this.work, nodes: this.nodes };
  }
}

const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
for (const id of readdirSync(I).sort()) {
  const puzzle = readPuzzle(readFileSync(join(I, id, 'puzzle.txt'), 'utf8'));
  const solver = new Solver(puzzle);
  const { grid, solved, work, nodes } = solver.solve();
  if (process.env.MAKEFUN_DEBUG) {
    console.error(`${id} ${puzzle.width}x${puzzle.height} solved=${solved} work=${work} nodes=${nodes}`);
  }
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), gridText(puzzle, grid));
}
