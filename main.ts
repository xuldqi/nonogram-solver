// Nonogram solver: exact DP line solving + propagation + probing + DFS.
//
// Written from scratch in this session from the kit's rules only.
// Deterministic: every budget is a work counter, never the wall clock, so two
// executions on the same set produce byte-identical output.
// Node 22 runs this file directly (erasable TypeScript only).

import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const UNKNOWN = 0;
const EMPTY = 1;
const FILLED = 2;
const COUNT_CAP = 1000000;

// Reusable DP scratch (solveLine/countLine are never re-entrant).
const DP = {
  fwd: new Uint8Array(0), bwd: new Uint8Array(0),
  cf: new Int32Array(0), cb: new Int32Array(0),
  badFill: new Int32Array(0), badEmpty: new Int32Array(0),
  diff: new Int32Array(0), diffF: new Float64Array(0),
  n: 0, k: 0,
};
function dpEnsure(n, k) {
  if (DP.n < n + 1 || DP.k < k + 1) {
    const N = Math.max(DP.n, n + 1);
    const K = Math.max(DP.k, k + 1);
    DP.fwd = new Uint8Array(N * K);
    DP.bwd = new Uint8Array(N * K);
    DP.cf = new Int32Array(N * K);
    DP.cb = new Int32Array(N * K);
    DP.n = N; DP.k = K;
  }
  if (DP.badFill.length < n + 1) {
    DP.badFill = new Int32Array(n + 1);
    DP.badEmpty = new Int32Array(n + 1);
    DP.diff = new Int32Array(n + 1);
    DP.diffF = new Float64Array(n + 1);
  }
}

// Reusable propagation scratch (propagate is never re-entrant).
const PROP = { queue: [], inQueue: new Uint8Array(0), changed: [], forced: new Int8Array(0) };
function propEnsure(totalLines, maxN) {
  if (PROP.inQueue.length < totalLines) PROP.inQueue = new Uint8Array(totalLines);
  if (PROP.forced.length < maxN) PROP.forced = new Int8Array(maxN);
}

// ---------------------------------------------------------------- line DP --
// solveLine(cells, blocks, forcedOut): exact per-cell forced values for one
// line. cells: Int8Array of UNKNOWN/EMPTY/FILLED, length n. blocks: lengths.
// Returns true when the line is consistent; forcedOut[i] is 0 (not forced),
// EMPTY or FILLED. Prefix/suffix DP: fwd[i][j] = first j blocks fit in cells
// [0, i); bwd[i][j] = blocks j.. fit in cells [i, n). A block start needs the
// cell before it empty (or the line edge), a block end the cell after it empty.
function solveLine(cells, n, blocks, forcedOut) {
  const k = blocks.length;
  const W = k + 1;
  dpEnsure(n, k);
  const { fwd, bwd, badFill, badEmpty, diff } = DP;
  badFill[0] = 0; badEmpty[0] = 0;
  for (let i = 0; i < n; i++) {
    badFill[i + 1] = badFill[i] + (cells[i] === EMPTY ? 1 : 0);
    badEmpty[i + 1] = badEmpty[i] + (cells[i] === FILLED ? 1 : 0);
  }
  const fillable = (a, b) => badFill[b] - badFill[a] === 0;

  fwd[0] = 1;
  for (let j = 1; j <= k; j++) fwd[j] = 0;
  for (let i = 1; i <= n; i++) fwd[i * W] = cells[i - 1] !== FILLED && fwd[(i - 1) * W] ? 1 : 0;
  for (let i = 1; i <= n; i++) {
    for (let j = 1; j <= k; j++) {
      let v = 0;
      if (cells[i - 1] !== FILLED && fwd[(i - 1) * W + j]) v = 1;
      else {
        const b = blocks[j - 1];
        const s = i - b;
        if (s >= 0 && fillable(s, i)) {
          if (s === 0) { if (j - 1 === 0) v = 1; }
          else if (cells[s - 1] !== FILLED && fwd[(s - 1) * W + (j - 1)]) v = 1;
        }
      }
      fwd[i * W + j] = v;
    }
  }
  bwd[n * W + k] = 1;
  for (let j = 0; j < k; j++) bwd[n * W + j] = 0;
  for (let i = n - 1; i >= 0; i--) bwd[i * W + k] = cells[i] !== FILLED && bwd[(i + 1) * W + k] ? 1 : 0;
  for (let i = n - 1; i >= 0; i--) {
    for (let j = k - 1; j >= 0; j--) {
      let v = 0;
      if (cells[i] !== FILLED && bwd[(i + 1) * W + j]) v = 1;
      else {
        const b = blocks[j];
        const e = i + b;
        if (e <= n && fillable(i, e)) {
          if (e === n) { if (j + 1 === k) v = 1; }
          else if (cells[e] !== FILLED && bwd[(e + 1) * W + (j + 1)]) v = 1;
        }
      }
      bwd[i * W + j] = v;
    }
  }
  if (!fwd[n * W + k]) return false;

  // Valid starts per block: where block j may begin.
  diff.fill(0, 0, n + 1);
  for (let j = 0; j < k; j++) {
    const b = blocks[j];
    for (let s = 0; s + b <= n; s++) {
      if (!fillable(s, s + b)) continue;
      const before = s === 0 ? j === 0 : cells[s - 1] !== FILLED && fwd[(s - 1) * W + j] === 1;
      if (!before) continue;
      const e = s + b;
      const after = e === n ? j + 1 === k : cells[e] !== FILLED && bwd[(e + 1) * W + (j + 1)] === 1;
      if (!after) continue;
      diff[s]++; diff[e]--;
    }
  }
  let run = 0;
  for (let c = 0; c < n; c++) {
    forcedOut[c] = 0;
    run += diff[c];
    const canF = run > 0;
    let canE = false;
    if (cells[c] !== FILLED) {
      for (let j = 0; j <= k; j++) {
        if (fwd[c * W + j] && bwd[(c + 1) * W + j]) { canE = true; break; }
      }
    }
    if (!canF && !canE) return false;
    if (canF && !canE) forcedOut[c] = FILLED;
    else if (canE && !canF) forcedOut[c] = EMPTY;
  }
  return true;
}

// countLine(cells, blocks): number of valid placements (capped) and, per cell,
// how many of them fill it. Used only to pick a branching cell.
function countLine(cells, n, blocks) {
  const k = blocks.length;
  const W = k + 1;
  dpEnsure(n, k);
  const { cf, cb, badFill, diffF } = DP;
  badFill[0] = 0;
  for (let i = 0; i < n; i++) badFill[i + 1] = badFill[i] + (cells[i] === EMPTY ? 1 : 0);
  const fillable = (a, b) => badFill[b] - badFill[a] === 0;
  const cap = (v) => (v > COUNT_CAP ? COUNT_CAP : v);

  cf[0] = 1;
  for (let j = 1; j <= k; j++) cf[j] = 0;
  for (let i = 1; i <= n; i++) cf[i * W] = cells[i - 1] !== FILLED ? cf[(i - 1) * W] : 0;
  for (let i = 1; i <= n; i++) {
    for (let j = 1; j <= k; j++) {
      let v = 0;
      if (cells[i - 1] !== FILLED) v += cf[(i - 1) * W + j];
      const b = blocks[j - 1];
      const s = i - b;
      if (s >= 0 && fillable(s, i)) {
        if (s === 0) { if (j - 1 === 0) v += 1; }
        else if (cells[s - 1] !== FILLED) v += cf[(s - 1) * W + (j - 1)];
      }
      cf[i * W + j] = cap(v);
    }
  }
  cb[n * W + k] = 1;
  for (let j = 0; j < k; j++) cb[n * W + j] = 0;
  for (let i = n - 1; i >= 0; i--) cb[i * W + k] = cells[i] !== FILLED ? cb[(i + 1) * W + k] : 0;
  for (let i = n - 1; i >= 0; i--) {
    for (let j = k - 1; j >= 0; j--) {
      let v = 0;
      if (cells[i] !== FILLED) v += cb[(i + 1) * W + j];
      const b = blocks[j];
      const e = i + b;
      if (e <= n && fillable(i, e)) {
        if (e === n) { if (j + 1 === k) v += 1; }
        else if (cells[e] !== FILLED) v += cb[(e + 1) * W + (j + 1)];
      }
      cb[i * W + j] = cap(v);
    }
  }
  const total = cf[n * W + k];
  const fillCount = new Int32Array(n);
  if (total > 0) {
    diffF.fill(0, 0, n + 1);
    for (let j = 0; j < k; j++) {
      const b = blocks[j];
      for (let s = 0; s + b <= n; s++) {
        if (!fillable(s, s + b)) continue;
        const before = s === 0 ? (j === 0 ? 1 : 0) : (cells[s - 1] !== FILLED ? cf[(s - 1) * W + j] : 0);
        if (!before) continue;
        const e = s + b;
        const after = e === n ? (j + 1 === k ? 1 : 0) : (cells[e] !== FILLED ? cb[(e + 1) * W + (j + 1)] : 0);
        if (!after) continue;
        const w = Math.min(COUNT_CAP, before * after);
        diffF[s] += w; diffF[e] -= w;
      }
    }
    let run = 0;
    for (let c = 0; c < n; c++) { run += diffF[c]; fillCount[c] = run > COUNT_CAP ? COUNT_CAP : Math.round(run); }
  }
  return { total, fillCount };
}

// ---------------------------------------------------------------- puzzle ----
// Grid: Int8Array(W*H), row-major. Lines: rows 0..H-1, cols H..H+W-1.
// counts: { total, perLine } — unknown-cell counts, kept in sync by applyLine.

function makeCounts(W, H) {
  const perLine = new Int32Array(H + W);
  for (let y = 0; y < H; y++) perLine[y] = W;
  for (let x = 0; x < W; x++) perLine[H + x] = H;
  return { total: W * H, perLine };
}

function copyCounts(counts) {
  return { total: counts.total, perLine: counts.perLine.slice() };
}

function setCell(grid, counts, W, H, idx, value) {
  if (grid[idx] !== UNKNOWN) return;
  grid[idx] = value;
  counts.total--;
  const y = Math.floor(idx / W);
  counts.perLine[y]--;
  counts.perLine[H + (idx - y * W)]--;
}

function lineCells(grid, W, H, line, buf) {
  if (line < H) {
    const off = line * W;
    for (let x = 0; x < W; x++) buf[x] = grid[off + x];
    return W;
  }
  const c = line - H;
  for (let y = 0; y < H; y++) buf[y] = grid[y * W + c];
  return H;
}

function applyLine(grid, counts, W, H, line, forced, n, changed) {
  if (line < H) {
    const off = line * W;
    for (let x = 0; x < n; x++) {
      const f = forced[x];
      if (f && grid[off + x] === UNKNOWN) {
        grid[off + x] = f;
        counts.total--;
        counts.perLine[line]--;
        counts.perLine[H + x]--;
        changed.push(off + x);
      }
    }
  } else {
    const c = line - H;
    for (let y = 0; y < n; y++) {
      const f = forced[y];
      if (f && grid[y * W + c] === UNKNOWN) {
        grid[y * W + c] = f;
        counts.total--;
        counts.perLine[y]--;
        counts.perLine[line]--;
        changed.push(y * W + c);
      }
    }
  }
}

// Propagate to a fixed point. seeds is null (all lines) or the list of lines
// to start from: only lines containing a changed cell can need re-solving,
// so starting from the changed cells' lines is complete. Returns 'ok' or
// 'contradiction'.
function propagate(grid, counts, W, H, rowClues, colClues, scratch, seeds) {
  const totalLines = H + W;
  propEnsure(totalLines, Math.max(W, H));
  const { queue, inQueue, changed, forced } = PROP;
  queue.length = 0;
  inQueue.fill(0, 0, totalLines);
  if (seeds === null || seeds === undefined) {
    for (let i = 0; i < totalLines; i++) { queue.push(i); inQueue[i] = 1; }
  } else {
    for (const line of seeds) {
      if (!inQueue[line]) { queue.push(line); inQueue[line] = 1; }
    }
  }
  while (queue.length) {
    const line = queue.pop();
    inQueue[line] = 0;
    const isRow = line < H;
    const blocks = isRow ? rowClues[line] : colClues[line - H];
    const n = isRow ? W : H;
    lineCells(grid, W, H, line, scratch);
    if (!solveLine(scratch, n, blocks, forced)) return 'contradiction';
    changed.length = 0;
    applyLine(grid, counts, W, H, line, forced, n, changed);
    for (const idx of changed) {
      const y = Math.floor(idx / W);
      const x = idx - y * W;
      if (y !== line && !inQueue[y]) { queue.push(y); inQueue[y] = 1; }
      const cc = H + x;
      if (cc !== line && !inQueue[cc]) { queue.push(cc); inQueue[cc] = 1; }
    }
  }
  return 'ok';
}

// Pick a branching cell: among lines with few unknowns, the one with the
// fewest placements (>1); then the unknown cell whose fill ratio is closest
// to one half. Deterministic.
function pickBranch(grid, counts, W, H, rowClues, colClues, scratch) {
  const totalLines = H + W;
  let bestUnk = Infinity;
  for (let line = 0; line < totalLines; line++) {
    const u = counts.perLine[line];
    if (u > 0 && u < bestUnk) bestUnk = u;
  }
  if (bestUnk === Infinity) return -1;
  let bestTotal = Infinity;
  let bestCounts = null;
  let bestLine = -1;
  for (let line = 0; line < totalLines; line++) {
    const u = counts.perLine[line];
    if (u === 0 || u > Math.min(bestUnk + 2, 10)) continue;
    const isRow = line < H;
    const blocks = isRow ? rowClues[line] : colClues[line - H];
    const n = isRow ? W : H;
    lineCells(grid, W, H, line, scratch);
    const { total, fillCount } = countLine(scratch, n, blocks);
    if (total > 1 && total < bestTotal) {
      bestTotal = total;
      bestLine = line;
      bestCounts = fillCount;
    }
  }
  if (bestLine < 0) {
    // No line had a countable placement set; take the fewest-unknowns line.
    for (let line = 0; line < totalLines; line++) {
      if (counts.perLine[line] === bestUnk) { bestLine = line; break; }
    }
  }
  const line = bestLine;
  const isRow = line < H;
  const n = isRow ? W : H;
  lineCells(grid, W, H, line, scratch);
  if (bestCounts) {
    let bestCell = -1;
    let bestScore = -1;
    for (let i = 0; i < n; i++) {
      if (scratch[i] !== UNKNOWN) continue;
      const f = bestCounts[i];
      const score = Math.min(f, bestTotal - f);
      if (score > bestScore) { bestScore = score; bestCell = i; }
    }
    if (bestCell >= 0) return isRow ? line * W + bestCell : bestCell * W + (line - H);
  }
  for (let i = 0; i < n; i++) {
    if (scratch[i] === UNKNOWN) return isRow ? line * W + i : i * W + (line - H);
  }
  return -1;
}

// Probe one round: test unknown cells of the tightest lines, both values.
// A contradiction fixes the opposite value; a cell forced to the SAME value
// under both hypotheses is forced unconditionally (agreement probing).
// Returns the fixed cell indices. budget: { left } counts trial propagations.
function probeRound(grid, counts, W, H, rowClues, colClues, scratch, budget, maxCandidates) {
  const ranked = [];
  const totalLines = H + W;
  for (let line = 0; line < totalLines; line++) {
    const u = counts.perLine[line];
    if (u) ranked.push([u, line]);
  }
  ranked.sort((a, b) => (a[0] - b[0]) || (a[1] - b[1]));
  const candidates = [];
  for (const [, line] of ranked) {
    const isRow = line < H;
    const n = isRow ? W : H;
    lineCells(grid, W, H, line, scratch);
    for (let i = 0; i < n; i++) {
      if (scratch[i] !== UNKNOWN) continue;
      candidates.push(isRow ? line * W + i : i * W + (line - H));
      if (candidates.length >= maxCandidates) break;
    }
    if (candidates.length >= maxCandidates) break;
  }
  const fixed = [];
  for (const idx of candidates) {
    if (grid[idx] !== UNKNOWN) continue;
    if (budget.left <= 0) break;
    let contraF = false, contraE = false;
    let trialF = null, trialE = null;
    for (const value of [FILLED, EMPTY]) {
      if (budget.left <= 0) break;
      const trial = grid.slice();
      const tc = copyCounts(counts);
      setCell(trial, tc, W, H, idx, value);
      budget.left--;
      const ty = Math.floor(idx / W);
      if (propagate(trial, tc, W, H, rowClues, colClues, scratch, [ty, H + (idx - ty * W)]) === 'contradiction') {
        if (value === FILLED) contraF = true; else contraE = true;
      } else if (value === FILLED) trialF = trial; else trialE = trial;
    }
    if (contraF && !contraE) { setCell(grid, counts, W, H, idx, EMPTY); fixed.push(idx); continue; }
    if (contraE && !contraF) { setCell(grid, counts, W, H, idx, FILLED); fixed.push(idx); continue; }
    if (contraF && contraE) continue;
    if (trialF && trialE) {
      for (let i = 0; i < grid.length; i++) {
        if (grid[i] === UNKNOWN && trialF[i] !== UNKNOWN && trialF[i] === trialE[i]) {
          setCell(grid, counts, W, H, i, trialF[i]); fixed.push(i);
        }
      }
    }
  }
  return fixed;
}

// DFS with a node budget (shared counter object). Returns the solved grid,
// null (proven unsolvable under this node), or 'budget'.
function dfs(grid, counts, W, H, rowClues, colClues, scratch, budget, seed) {
  budget.nodes++;
  if (budget.nodes > budget.maxNodes) return 'budget';
  let seeds = null;
  if (seed >= 0) {
    const sy = Math.floor(seed / W);
    seeds = [sy, H + (seed - sy * W)];
  }
  if (propagate(grid, counts, W, H, rowClues, colClues, scratch, seeds) === 'contradiction') return null;
  if (counts.total === 0) return grid;
  const idx = pickBranch(grid, counts, W, H, rowClues, colClues, scratch);
  if (idx < 0) return grid;
  for (const value of [FILLED, EMPTY]) {
    const next = grid.slice();
    const nc = copyCounts(counts);
    setCell(next, nc, W, H, idx, value);
    const res = dfs(next, nc, W, H, rowClues, colClues, scratch, budget, idx);
    if (res === 'budget') return 'budget';
    if (res) return res;
  }
  return null;
}

function solvePuzzle(puzzle) {
  const { W, H, rowClues, colClues } = puzzle;
  const cells = W * H;
  const scratch = new Int8Array(Math.max(W, H));
  const grid = new Int8Array(cells); // all UNKNOWN
  const counts = makeCounts(W, H);
  // Budgets by size (work counters, not time).
  let probeBudget, dfsBudget, probeCandidates;
  if (cells <= 1000) { probeBudget = 4000; dfsBudget = 60000; probeCandidates = 200; }
  else if (cells <= 2500) { probeBudget = 12000; dfsBudget = 30000; probeCandidates = 1000; }
  else { probeBudget = 1000; dfsBudget = 1500; probeCandidates = 500; }

  if (propagate(grid, counts, W, H, rowClues, colClues, scratch, null) === 'contradiction') {
    return grid; // invalid puzzle; emit the blank grid in format
  }
  // Probing rounds until a round fixes nothing or the budget runs out.
  const budget = { left: probeBudget };
  for (let round = 0; round < 12; round++) {
    if (counts.total === 0) break;
    if (budget.left <= 0) break;
    const fixed = probeRound(grid, counts, W, H, rowClues, colClues, scratch, budget, probeCandidates);
    if (fixed.length === 0) break;
    const seeds = [];
    const seen = new Set();
    for (const idx of fixed) {
      const fy = Math.floor(idx / W);
      const fx = idx - fy * W;
      if (!seen.has(fy)) { seen.add(fy); seeds.push(fy); }
      if (!seen.has(H + fx)) { seen.add(H + fx); seeds.push(H + fx); }
    }
    if (propagate(grid, counts, W, H, rowClues, colClues, scratch, seeds) === 'contradiction') break;
  }
  if (counts.total === 0) return grid;
  const dfsBudgetState = { nodes: 0, maxNodes: dfsBudget };
  const solved = dfs(grid, counts, W, H, rowClues, colClues, scratch, dfsBudgetState, -1);
  if (solved && solved !== 'budget') return solved;
  // Budget out (or proven unsolvable): return the best partial grid we have.
  return grid;
}

function readPuzzle(text) {
  const lines = text.trim().split('\n');
  const [W, H] = lines[0].split(' ').map(Number);
  const clue = (l) => (l.trim() === '0' ? [] : l.trim().split(/\s+/).map(Number));
  const rowClues = lines.slice(1, 1 + H).map(clue);
  const colClues = lines.slice(1 + H, 1 + H + W).map(clue);
  return { W, H, rowClues, colClues };
}

function gridText(grid, W, H) {
  const rows = [];
  for (let y = 0; y < H; y++) {
    let s = '';
    for (let x = 0; x < W; x++) s += grid[y * W + x] === FILLED ? '#' : '.';
    rows.push(s);
  }
  return rows.join('\n') + '\n';
}

function main() {
  const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
  const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
  for (const id of readdirSync(I).sort()) {
    const dir = join(I, id);
    let puzzle = null;
    try {
      puzzle = readPuzzle(readFileSync(join(dir, 'puzzle.txt'), 'utf8'));
    } catch {
      continue;
    }
    let grid;
    try {
      grid = solvePuzzle(puzzle);
    } catch {
      grid = new Int8Array(puzzle.W * puzzle.H);
    }
    mkdirSync(join(O, id), { recursive: true });
    writeFileSync(join(O, id, 'solution.txt'), gridText(grid, puzzle.W, puzzle.H));
  }
}

main();
