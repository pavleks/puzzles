import React, { useState, useEffect, useCallback, useRef } from 'react';
import { Undo, RotateCcw, X, Settings, Play, Pause, Lightbulb, AlertTriangle, Copy, Check } from 'lucide-react';
import { useTheme } from '../contexts/ThemeContext';
import { supabase } from '../utils/supabase/client';

type Difficulty = 'easy' | 'tricky' | 'hard';
type CellType = 'empty' | 'black' | 'bulb';

interface Cell {
  type: CellType;
  number?: number;
  isLit: boolean;
  isIllegal: boolean;
  hasError: boolean;
  isCorrect: boolean;
}

interface GameState {
  grid: Cell[][];
  solution: Cell[][];
  seed: string;
  gridSize: number;
  difficulty: Difficulty;
  timer: number;
  hintsUsed: number;
  isComplete: boolean;
  isPaused: boolean;
  lastSaved: number;
}

// Solver flags matching Simon Tatham's implementation
enum SolverFlags {
  F_SOLVE_FORCEUNIQUE = 1,    // All difficulties
  F_SOLVE_DISCOUNTSETS = 2,   // Tricky and Hard
  F_SOLVE_ALLOWRECURSE = 4    // Hard only
}

function flags_from_difficulty(difficulty: Difficulty): number {
  let flags = SolverFlags.F_SOLVE_FORCEUNIQUE;

  if (difficulty === 'tricky' || difficulty === 'hard') {
    flags |= SolverFlags.F_SOLVE_DISCOUNTSETS;
  }

  if (difficulty === 'hard') {
    flags |= SolverFlags.F_SOLVE_ALLOWRECURSE;
  }

  return flags;
}

interface SolverState {
  grid: Cell[][];
  possible: { canBeBulb: boolean; canBeEmpty: boolean }[][];
  flags: number;
  size: number;
  solutionCount: number;
}

/**
 * Light Up Solver - Simon Tatham's Algorithm
 * Implements constraint propagation with difficulty-based strategies
 */
class LightUpSolver {
  private state: SolverState;
  private size: number;

  constructor(grid: Cell[][], flags: number) {
    this.size = grid.length;
    this.state = {
      grid: grid.map(row => row.map(cell => ({ ...cell }))),
      possible: Array(this.size).fill(null).map(() =>
        Array(this.size).fill(null).map(() => ({ canBeBulb: true, canBeEmpty: true }))
      ),
      flags,
      size: this.size,
      solutionCount: 0
    };

    // Mark black cells as impossible
    for (let r = 0; r < this.size; r++) {
      for (let c = 0; c < this.size; c++) {
        if (grid[r][c].type === 'black') {
          this.state.possible[r][c].canBeBulb = false;
          this.state.possible[r][c].canBeEmpty = false;
        }
      }
    }
  }

  solve(): Cell[][] | null {
    // Initialize solution count for uniqueness checking
    this.state.solutionCount = 0;

    // Run constraint propagation
    let changed = true;
    let iterations = 0;
    const maxIterations = 1000;

    while (changed && iterations < maxIterations) {
      changed = false;
      iterations++;

      // Rule 1: Cells lit by existing bulbs can't have bulbs
      changed = this.propagateLighting() || changed;

      // Rule 2: Black cells with numbers must have exact count
      changed = this.propagateNumberConstraints() || changed;

      // Rule 3: Unlit cells must have a bulb somewhere
      changed = this.propagateUnlitCells() || changed;

      // Rule 4 (Tricky+): Set discounting
      if (this.state.flags & SolverFlags.F_SOLVE_DISCOUNTSETS) {
        changed = this.propagateSetDiscounting() || changed;
      }
    }

    // Check if complete after constraint propagation
    if (this.isComplete()) {
      return this.state.grid;
    }

    // Check if we need recursion (Hard only)
    if (this.state.flags & SolverFlags.F_SOLVE_ALLOWRECURSE) {
      // Count all solutions if uniqueness is required
      if (this.state.flags & SolverFlags.F_SOLVE_FORCEUNIQUE) {
        this.countAllSolutions();
        if (this.state.solutionCount === 1) {
          // Return the solution found during counting
          return this.solveRecursive();
        } else {
          // Either no solution or multiple solutions
          return null;
        }
      } else {
        // Just find any solution
        return this.solveRecursive();
      }
    }

    return null;
  }

  private propagateLighting(): boolean {
    let changed = false;

    for (let r = 0; r < this.size; r++) {
      for (let c = 0; c < this.size; c++) {
        if (this.state.grid[r][c].type === 'bulb') {
          // Mark line of sight as impossible for bulbs
          const dirs = [[-1, 0], [1, 0], [0, -1], [0, 1]] as const;
          for (const [dr, dc] of dirs) {
            let nr = r + dr, nc = c + dc;
            while (nr >= 0 && nr < this.size && nc >= 0 && nc < this.size) {
              if (this.state.grid[nr][nc].type === 'black') break;
              if (this.state.possible[nr][nc].canBeBulb && this.state.grid[nr][nc].type !== 'bulb') {
                this.state.possible[nr][nc].canBeBulb = false;
                this.state.possible[nr][nc].canBeEmpty = true;
                changed = true;
              }
              nr += dr; nc += dc;
            }
          }
        }
      }
    }

    return changed;
  }

  private propagateNumberConstraints(): boolean {
    let changed = false;

    for (let r = 0; r < this.size; r++) {
      for (let c = 0; c < this.size; c++) {
        if (this.state.grid[r][c].type === 'black' && this.state.grid[r][c].number !== undefined) {
          const required = this.state.grid[r][c].number!;
          const dirs = [[-1, 0], [1, 0], [0, -1], [0, 1]] as const;

          const adjacent: [number, number][] = [];
          let bulbCount = 0;
          let possibleCount = 0;

          for (const [dr, dc] of dirs) {
            const nr = r + dr, nc = c + dc;
            if (nr >= 0 && nr < this.size && nc >= 0 && nc < this.size) {
              if (this.state.grid[nr][nc].type === 'bulb') {
                bulbCount++;
              } else if (this.state.grid[nr][nc].type === 'empty') {
                adjacent.push([nr, nc]);
                if (this.state.possible[nr][nc].canBeBulb) {
                  possibleCount++;
                }
              }
            }
          }

          // If we have exactly the right number, place bulbs
          if (bulbCount + possibleCount === required) {
            for (const [nr, nc] of adjacent) {
              if (this.state.possible[nr][nc].canBeBulb && this.state.grid[nr][nc].type !== 'bulb') {
                this.state.grid[nr][nc].type = 'bulb';
                this.state.possible[nr][nc].canBeBulb = true;
                this.state.possible[nr][nc].canBeEmpty = false;
                changed = true;
              }
            }
          }

          // If we already have enough bulbs, mark adjacent as impossible
          if (bulbCount === required) {
            for (const [nr, nc] of adjacent) {
              if (this.state.possible[nr][nc].canBeBulb) {
                this.state.possible[nr][nc].canBeBulb = false;
                this.state.possible[nr][nc].canBeEmpty = true;
                changed = true;
              }
            }
          }
        }
      }
    }

    return changed;
  }

  private propagateUnlitCells(): boolean {
    let changed = false;

    for (let r = 0; r < this.size; r++) {
      for (let c = 0; c < this.size; c++) {
        if (this.state.grid[r][c].type === 'empty' && !this.isLitInState(r, c)) {
          // This cell must be lit - find possible bulb positions
          const positions = this.getPossibleBulbPositions(r, c);

          if (positions.length === 1) {
            // Only one position can light this cell - place bulb there
            const [br, bc] = positions[0];
            if (this.state.grid[br][bc].type !== 'bulb') {
              this.state.grid[br][bc].type = 'bulb';
              this.state.possible[br][bc].canBeBulb = true;
              this.state.possible[br][bc].canBeEmpty = false;
              changed = true;
            }
          } else if (positions.length === 0) {
            // No way to light this cell - puzzle is invalid
            return false;
          }
        }
      }
    }

    return changed;
  }

  private propagateSetDiscounting(): boolean {
    let changed = false;

    // Strategy 1: discount_unlit
    changed = this.discountUnlit() || changed;

    // Strategy 2: discount_clue
    changed = this.discountClue() || changed;

    return changed;
  }

  private discountUnlit(): boolean {
    let changed = false;

    // Find all unlit cells and their possible lighting positions
    const unlitCells: { r: number; c: number; positions: Set<string> }[] = [];

    for (let r = 0; r < this.size; r++) {
      for (let c = 0; c < this.size; c++) {
        if (this.state.grid[r][c].type === 'empty' && !this.isLitInState(r, c)) {
          const positions = this.getPossibleBulbPositions(r, c);
          const posSet = new Set(positions.map(([pr, pc]) => `${pr},${pc}`));

          if (posSet.size === 0) continue;

          unlitCells.push({ r, c, positions: posSet });
        }
      }
    }

    // Compare pairs - if A's positions are subset of B's, deduce from difference
    for (let i = 0; i < unlitCells.length; i++) {
      const cellA = unlitCells[i];

      for (let j = i + 1; j < unlitCells.length; j++) {
        const cellB = unlitCells[j];

        // Check if A is subset of B
        let aIsSubsetOfB = true;
        cellA.positions.forEach(pos => {
          if (!cellB.positions.has(pos)) aIsSubsetOfB = false;
        });

        if (aIsSubsetOfB && cellA.positions.size < cellB.positions.size) {
          const extraInB: string[] = [];
          cellB.positions.forEach(pos => {
            if (!cellA.positions.has(pos)) extraInB.push(pos);
          });

          if (extraInB.length === 1) {
            const [pr, pc] = extraInB[0].split(',').map(Number);
            if (this.state.grid[pr][pc].type !== 'bulb' && this.state.possible[pr][pc].canBeBulb) {
              this.state.grid[pr][pc].type = 'bulb';
              this.state.possible[pr][pc].canBeBulb = true;
              this.state.possible[pr][pc].canBeEmpty = false;
              changed = true;
            }
          }
        }

        // Check if B is subset of A (symmetric case)
        let bIsSubsetOfA = true;
        cellB.positions.forEach(pos => {
          if (!cellA.positions.has(pos)) bIsSubsetOfA = false;
        });

        if (bIsSubsetOfA && cellB.positions.size < cellA.positions.size) {
          const extraInA: string[] = [];
          cellA.positions.forEach(pos => {
            if (!cellB.positions.has(pos)) extraInA.push(pos);
          });

          if (extraInA.length === 1) {
            const [pr, pc] = extraInA[0].split(',').map(Number);
            if (this.state.grid[pr][pc].type !== 'bulb' && this.state.possible[pr][pc].canBeBulb) {
              this.state.grid[pr][pc].type = 'bulb';
              this.state.possible[pr][pc].canBeBulb = true;
              this.state.possible[pr][pc].canBeEmpty = false;
              changed = true;
            }
          }
        }
      }
    }

    return changed;
  }

  private discountClue(): boolean {
    let changed = false;

    for (let r = 0; r < this.size; r++) {
      for (let c = 0; c < this.size; c++) {
        if (this.state.grid[r][c].type === 'black' && this.state.grid[r][c].number !== undefined) {
          const required = this.state.grid[r][c].number!;
          const dirs = [[-1, 0], [1, 0], [0, -1], [0, 1]] as const;

          let bulbCount = 0;
          const possiblePositions: [number, number][] = [];

          for (const [dr, dc] of dirs) {
            const nr = r + dr, nc = c + dc;
            if (nr >= 0 && nr < this.size && nc >= 0 && nc < this.size) {
              if (this.state.grid[nr][nc].type === 'bulb') {
                bulbCount++;
              } else if (this.state.grid[nr][nc].type === 'empty' && this.state.possible[nr][nc].canBeBulb) {
                possiblePositions.push([nr, nc]);
              }
            }
          }

          const needed = required - bulbCount;

          if (needed > 0 && possiblePositions.length === needed + 1) {
            for (const [pr, pc] of possiblePositions) {
              const otherPositions = possiblePositions.filter(([r2, c2]) => r2 !== pr || c2 !== pc);

              let wouldViolate = false;
              for (const [or, oc] of otherPositions) {
                const dirs2 = [[-1, 0], [1, 0], [0, -1], [0, 1]] as const;
                for (const [dr, dc] of dirs2) {
                  let nr = or + dr, nc = oc + dc;
                  while (nr >= 0 && nr < this.size && nc >= 0 && nc < this.size) {
                    if (this.state.grid[nr][nc].type === 'black') break;
                    if (otherPositions.some(([r3, c3]) => r3 === nr && c3 === nc)) {
                      wouldViolate = true;
                      break;
                    }
                    nr += dr; nc += dc;
                  }
                  if (wouldViolate) break;
                }
                if (wouldViolate) break;
              }

              if (wouldViolate && this.state.grid[pr][pc].type !== 'bulb') {
                this.state.grid[pr][pc].type = 'bulb';
                this.state.possible[pr][pc].canBeBulb = true;
                this.state.possible[pr][pc].canBeEmpty = false;
                changed = true;
              }
            }
          }
        }
      }
    }

    return changed;
  }

  private countAllSolutions(): void {
    this.state.solutionCount = 0;
    this.countSolutionsRecursive();
  }

  private countSolutionsRecursive(): void {
    if (this.state.solutionCount > 1) return;

    let changed = true;
    let iterations = 0;
    const maxIterations = 1000;

    while (changed && iterations < maxIterations) {
      changed = false;
      iterations++;

      changed = this.propagateLighting() || changed;
      changed = this.propagateNumberConstraints() || changed;
      changed = this.propagateUnlitCells() || changed;

      if (this.state.flags & SolverFlags.F_SOLVE_DISCOUNTSETS) {
        changed = this.propagateSetDiscounting() || changed;
      }
    }

    if (this.isComplete()) {
      this.state.solutionCount = this.state.solutionCount + 1;
      return;
    }

    for (let r = 0; r < this.size; r++) {
      for (let c = 0; c < this.size; c++) {
        if (this.state.grid[r][c].type === 'empty' && this.state.possible[r][c].canBeBulb) {
          const savedGrid = this.state.grid.map(row => row.map(cell => ({ ...cell })));
          const savedPossible = this.state.possible.map(row => row.map(col => ({ ...col })));

          this.state.grid[r][c].type = 'bulb';
          this.state.possible[r][c].canBeBulb = true;
          this.state.possible[r][c].canBeEmpty = false;
          this.countSolutionsRecursive();

          this.state.grid = savedGrid;
          this.state.possible = savedPossible;
          this.state.possible[r][c].canBeBulb = false;
          this.state.possible[r][c].canBeEmpty = true;
          this.countSolutionsRecursive();

          return;
        }
      }
    }
  }

  private solveRecursive(): Cell[][] | null {
    for (let r = 0; r < this.size; r++) {
      for (let c = 0; c < this.size; c++) {
        if (this.state.grid[r][c].type === 'empty' && this.state.possible[r][c].canBeBulb) {
          const savedGrid = this.state.grid.map(row => row.map(cell => ({ ...cell })));
          const savedPossible = this.state.possible.map(row => row.map(col => ({ ...col })));

          this.state.grid[r][c].type = 'bulb';
          this.state.possible[r][c].canBeBulb = true;
          this.state.possible[r][c].canBeEmpty = false;

          const result1 = this.solve();
          if (result1 && this.isValidSolution(result1)) {
            return result1;
          }

          this.state.grid = savedGrid;
          this.state.possible = savedPossible;
          this.state.possible[r][c].canBeBulb = false;
          this.state.possible[r][c].canBeEmpty = true;

          const result2 = this.solve();
          if (result2 && this.isValidSolution(result2)) {
            return result2;
          }

          return null;
        }
      }
    }

    return this.isComplete() ? this.state.grid : null;
  }

  private isLitInState(r: number, c: number): boolean {
    if (this.state.grid[r][c].type === 'bulb') return true;

    const dirs = [[-1, 0], [1, 0], [0, -1], [0, 1]] as const;
    for (const [dr, dc] of dirs) {
      let nr = r + dr, nc = c + dc;
      while (nr >= 0 && nr < this.size && nc >= 0 && nc < this.size) {
        if (this.state.grid[nr][nc].type === 'black') break;
        if (this.state.grid[nr][nc].type === 'bulb') return true;
        nr += dr; nc += dc;
      }
    }
    return false;
  }

  private getPossibleBulbPositions(r: number, c: number): [number, number][] {
    const positions: [number, number][] = [];

    if (this.state.possible[r][c].canBeBulb) {
      positions.push([r, c]);
    }

    const dirs = [[-1, 0], [1, 0], [0, -1], [0, 1]] as const;
    for (const [dr, dc] of dirs) {
      let nr = r + dr, nc = c + dc;
      while (nr >= 0 && nr < this.size && nc >= 0 && nc < this.size) {
        if (this.state.grid[nr][nc].type === 'black') break;
        if (this.state.possible[nr][nc].canBeBulb) {
          positions.push([nr, nc]);
        }
        nr += dr; nc += dc;
      }
    }

    return positions;
  }

  private isComplete(): boolean {
    for (let r = 0; r < this.size; r++) {
      for (let c = 0; c < this.size; c++) {
        if (this.state.grid[r][c].type === 'empty' && !this.isLitInState(r, c)) {
          return false;
        }
      }
    }
    return this.isValidSolution(this.state.grid);
  }

  private isValidSolution(grid: Cell[][]): boolean {
    // Check no bulbs see each other
    for (let r = 0; r < this.size; r++) {
      for (let c = 0; c < this.size; c++) {
        if (grid[r][c].type === 'bulb') {
          const dirs = [[-1, 0], [1, 0], [0, -1], [0, 1]] as const;
          for (const [dr, dc] of dirs) {
            let nr = r + dr, nc = c + dc;
            while (nr >= 0 && nr < this.size && nc >= 0 && nc < this.size) {
              if (grid[nr][nc].type === 'black') break;
              if (grid[nr][nc].type === 'bulb') return false;
              nr += dr; nc += dc;
            }
          }
        }
      }
    }

    // Check number constraints
    for (let r = 0; r < this.size; r++) {
      for (let c = 0; c < this.size; c++) {
        if (grid[r][c].type === 'black' && grid[r][c].number !== undefined) {
          let count = 0;
          const dirs = [[-1, 0], [1, 0], [0, -1], [0, 1]] as const;
          for (const [dr, dc] of dirs) {
            const nr = r + dr, nc = c + dc;
            if (nr >= 0 && nr < this.size && nc >= 0 && nc < this.size && grid[nr][nc].type === 'bulb') {
              count++;
            }
          }
          if (count !== grid[r][c].number) return false;
        }
      }
    }

    return true;
  }
}

/**
 * Light Up Generator - Simon Tatham's Approach
 * Seed format: 7x7b20s4d0#663521595042540
 */
class LightUpGenerator {
  private size: number;
  private difficulty: Difficulty;
  private randomSeed: number;
  private fullSeed: string;

  constructor(size: number, difficulty: Difficulty, seed?: string) {
    this.size = size;
    this.difficulty = difficulty;

    if (seed) {
      const match = seed.match(/#(\d+)/);
      this.randomSeed = match ? parseInt(match[1]) : Math.floor(Math.random() * 1000000000000);
      this.fullSeed = seed;
    } else {
      this.randomSeed = Math.floor(Math.random() * 1000000000000);
      const blackPct = this.difficulty === 'easy' ? 10 : this.difficulty === 'tricky' ? 15 : 20;
      this.fullSeed = `${size}x${size}b${blackPct}s4d${this.difficulty === 'easy' ? 0 : this.difficulty === 'tricky' ? 1 : 2}#${this.randomSeed}`;
    }
  }

  getSeed(): string {
    return this.fullSeed;
  }

  seededRandom(): number {
    this.randomSeed = (this.randomSeed * 9301 + 49297) % 233280;
    return this.randomSeed / 233280;
  }

  generate(): { puzzle: Cell[][]; solution: Cell[][]; seed: string } {
    console.log(`🎲 [Light Up] Generating ${this.size}x${this.size} ${this.difficulty} - Seed: ${this.fullSeed}`);

    const maxAttempts = 10;
    for (let attempt = 0; attempt < maxAttempts; attempt++) {
      const result = this.generateAttempt();

      if (result) {
        if (this.validateDifficulty(result.puzzle)) {
          console.log(`✅ [Light Up] Valid ${this.difficulty} puzzle generated on attempt ${attempt + 1}`);
          return result;
        }
        console.log(`⚠️ [Light Up] Puzzle too easy for ${this.difficulty}, retrying... (attempt ${attempt + 1})`);
      }
    }

    console.log(`❌ [Light Up] Failed to generate valid puzzle after ${maxAttempts} attempts, using fallback`);
    return this.getFallbackPuzzle();
  }

  private generateAttempt(): { puzzle: Cell[][]; solution: Cell[][]; seed: string } | null {
    const grid: Cell[][] = Array(this.size).fill(null).map(() =>
      Array(this.size).fill(null).map(() => ({
        type: 'empty' as CellType,
        isLit: false,
        isIllegal: false,
        hasError: false,
        isCorrect: false
      }))
    );

    const blackPct = this.difficulty === 'easy' ? 0.10 :
                     this.difficulty === 'tricky' ? 0.15 : 0.20;
    const targetBlacks = Math.floor(this.size * this.size * blackPct);

    let placed = 0;
    let attempts = 0;
    while (placed < targetBlacks && attempts < 1000) {
      attempts++;
      const r = Math.floor(this.seededRandom() * this.size);
      const c = Math.floor(this.seededRandom() * this.size);

      if (grid[r][c].type === 'black') continue;

      grid[r][c].type = 'black';
      placed++;

      const rr = this.size - 1 - r;
      const rc = this.size - 1 - c;
      if ((rr !== r || rc !== c) && grid[rr][rc].type !== 'black') {
        grid[rr][rc].type = 'black';
        placed++;
      }
    }

    console.log(`🎲 [Light Up] Placed ${placed} black squares, attempting to solve...`);
    const solution = this.solve(grid);

    if (!solution) {
      console.log(`❌ [Light Up] Solver failed for ${this.size}x${this.size}`);
      return null;
    }

    console.log(`✅ [Light Up] Solved successfully!`);

    const cluePct = this.difficulty === 'easy' ? 0.7 :
                    this.difficulty === 'tricky' ? 0.5 : 0.3;

    for (let r = 0; r < this.size; r++) {
      for (let c = 0; c < this.size; c++) {
        if (grid[r][c].type === 'black' && this.seededRandom() < cluePct) {
          grid[r][c].number = this.countAdjacent(solution, r, c);
        }
      }
    }

    const puzzle = grid.map(row => row.map(cell => ({
      ...cell,
      type: cell.type === 'bulb' ? 'empty' as CellType : cell.type,
      isLit: false,
      isIllegal: false
    })));

    return { puzzle, solution, seed: this.fullSeed };
  }

  private validateDifficulty(puzzle: Cell[][]): boolean {
    const targetFlags = flags_from_difficulty(this.difficulty);
    const targetSolver = new LightUpSolver(puzzle, targetFlags);
    const targetSolution = targetSolver.solve();

    if (!targetSolution) {
      console.log(`⚠️ [Light Up] Puzzle not solvable at ${this.difficulty} difficulty`);
      return false;
    }

    if (this.difficulty === 'easy') {
      return true;
    }

    if (this.difficulty === 'tricky') {
      const easyFlags = SolverFlags.F_SOLVE_FORCEUNIQUE;
      const easySolver = new LightUpSolver(puzzle, easyFlags);
      const easySolution = easySolver.solve();

      if (easySolution) {
        console.log(`⚠️ [Light Up] Tricky puzzle is too easy (solvable with easy flags)`);
        return false;
      }
      return true;
    }

    if (this.difficulty === 'hard') {
      const trickyFlags = SolverFlags.F_SOLVE_FORCEUNIQUE | SolverFlags.F_SOLVE_DISCOUNTSETS;
      const trickySolver = new LightUpSolver(puzzle, trickyFlags);
      const trickySolution = trickySolver.solve();

      if (trickySolution) {
        console.log(`⚠️ [Light Up] Hard puzzle is too easy (solvable without recursion)`);
        return false;
      }

      const easyFlags = SolverFlags.F_SOLVE_FORCEUNIQUE;
      const easySolver = new LightUpSolver(puzzle, easyFlags);
      const easySolution = easySolver.solve();

      if (easySolution) {
        console.log(`⚠️ [Light Up] Hard puzzle is too easy (solvable with easy flags)`);
        return false;
      }

      return true;
    }

    return true;
  }

  solve(grid: Cell[][]): Cell[][] | null {
    const flags = flags_from_difficulty(this.difficulty);
    const solver = new LightUpSolver(grid, flags);
    return solver.solve();
  }

  isLit(grid: Cell[][], r: number, c: number): boolean {
    if (grid[r][c].type === 'bulb') return true;

    const dirs = [[-1, 0], [1, 0], [0, -1], [0, 1]] as const;
    for (const [dr, dc] of dirs) {
      let nr = r + dr, nc = c + dc;
      while (nr >= 0 && nr < this.size && nc >= 0 && nc < this.size) {
        if (grid[nr][nc].type === 'black') break;
        if (grid[nr][nc].type === 'bulb') return true;
        nr += dr; nc += dc;
      }
    }
    return false;
  }

  canPlaceBulb(grid: Cell[][], r: number, c: number): boolean {
    if (grid[r][c].type !== 'empty') return false;

    const dirs = [[-1, 0], [1, 0], [0, -1], [0, 1]] as const;
    for (const [dr, dc] of dirs) {
      let nr = r + dr, nc = c + dc;
      while (nr >= 0 && nr < this.size && nc >= 0 && nc < this.size) {
        if (grid[nr][nc].type === 'black') break;
        if (grid[nr][nc].type === 'bulb') return false;
        nr += dr; nc += dc;
      }
    }
    return true;
  }

  updateLighting(grid: Cell[][]): void {
    for (let r = 0; r < this.size; r++) {
      for (let c = 0; c < this.size; c++) {
        grid[r][c].isLit = false;
        grid[r][c].isIllegal = false;
      }
    }

    for (let r = 0; r < this.size; r++) {
      for (let c = 0; c < this.size; c++) {
        if (grid[r][c].type === 'bulb') {
          grid[r][c].isLit = true;
          const dirs = [[-1, 0], [1, 0], [0, -1], [0, 1]] as const;
          for (const [dr, dc] of dirs) {
            let nr = r + dr, nc = c + dc;
            while (nr >= 0 && nr < this.size && nc >= 0 && nc < this.size) {
              if (grid[nr][nc].type === 'black') break;
              if (grid[nr][nc].type === 'bulb') {
                grid[nr][nc].isIllegal = true;
                grid[r][c].isIllegal = true;
              }
              grid[nr][nc].isLit = true;
              nr += dr; nc += dc;
            }
          }
        }
      }
    }
  }

  isSolved(grid: Cell[][]): boolean {
    for (let r = 0; r < this.size; r++) {
      for (let c = 0; c < this.size; c++) {
        if (grid[r][c].type === 'empty' && !this.isLit(grid, r, c)) {
          return false;
        }
        if (grid[r][c].isIllegal) return false;
      }
    }
    return true;
  }

  countAdjacent(grid: Cell[][], r: number, c: number): number {
    let count = 0;
    const dirs = [[-1, 0], [1, 0], [0, -1], [0, 1]] as const;
    for (const [dr, dc] of dirs) {
      const nr = r + dr, nc = c + dc;
      if (nr >= 0 && nr < this.size && nc >= 0 && nc < this.size) {
        if (grid[nr][nc].type === 'bulb') count++;
      }
    }
    return count;
  }

  getFallbackPuzzle(): { puzzle: Cell[][]; solution: Cell[][]; seed: string } {
    const grid: Cell[][] = Array(this.size).fill(null).map(() =>
      Array(this.size).fill(null).map(() => ({
        type: 'empty' as CellType,
        isLit: false,
        isIllegal: false,
        hasError: false,
        isCorrect: false
      }))
    );

    if (this.size === 7) {
      const blacks: [number, number, number?][] = [
        [1, 1, 2], [1, 5, 1],
        [3, 2, 1], [3, 4, 2],
        [5, 1, 1], [5, 5, 2]
      ];
      blacks.forEach(([r, c, num]) => {
        grid[r][c].type = 'black';
        if (num !== undefined) grid[r][c].number = num;
      });
    } else if (this.size === 10) {
      const blacks: [number, number, number?][] = [
        [2, 2, 1], [2, 7, 2],
        [4, 4, 2], [5, 5, 1],
        [7, 2, 2], [7, 7, 1]
      ];
      blacks.forEach(([r, c, num]) => {
        grid[r][c].type = 'black';
        if (num !== undefined) grid[r][c].number = num;
      });
    } else {
      const blacks: [number, number, number?][] = [
        [2, 3, 2], [2, 10, 1],
        [5, 5, 2], [5, 8, 1],
        [8, 5, 1], [8, 8, 2],
        [11, 3, 1], [11, 10, 2]
      ];
      blacks.forEach(([r, c, num]) => {
        grid[r][c].type = 'black';
        if (num !== undefined) grid[r][c].number = num;
      });
    }

    const solution = this.solve(grid);
    return { puzzle: grid, solution: solution || grid, seed: this.fullSeed };
  }
}

function generateLightUpPuzzle(size: number, difficulty: Difficulty): { puzzle: Cell[][]; solution: Cell[][]; seed: string } {
  const gen = new LightUpGenerator(size, difficulty);
  return gen.generate();
}

export function LightUpGame() {
  const { theme } = useTheme();
  const [gridSize, setGridSize] = useState(7);
  const [difficulty, setDifficulty] = useState<Difficulty>('tricky');
  const [grid, setGrid] = useState<Cell[][]>([]);
  const [solution, setSolution] = useState<Cell[][]>([]);
  const [currentSeed, setCurrentSeed] = useState<string>('');
  const [showSettings, setShowSettings] = useState(false);
  const [showHintModal, setShowHintModal] = useState(false);
  const [hintMessage, setHintMessage] = useState('');
  const [seedCopied, setSeedCopied] = useState(false);
  const [history, setHistory] = useState<Cell[][][]>([]);
  const [timer, setTimer] = useState(0);
  const [isRunning, setIsRunning] = useState(false);
  const [isPaused, setIsPaused] = useState(false);
  const [hintsUsed, setHintsUsed] = useState(0);
  const [isComplete, setIsComplete] = useState(false);
  const saveTimeoutRef = useRef<ReturnType<typeof setTimeout> | null>(null);
  const [userId, setUserId] = useState<string | null>(null);
  const hasLoadedRef = useRef(false);

  useEffect(() => {
    const getUserId = async () => {
      const { data: { session } } = await supabase.auth.getSession();
      if (session?.user?.id) setUserId(session.user.id);
    };
    getUserId();
  }, []);

  const updateGridLighting = useCallback((newGrid: Cell[][]): Cell[][] => {
    const updated = newGrid.map(row => row.map(cell => ({ ...cell })));
    const size = updated.length;

    for (let r = 0; r < size; r++) {
      for (let c = 0; c < size; c++) {
        updated[r][c].isLit = false;
        updated[r][c].isIllegal = false;
        updated[r][c].hasError = false;
        updated[r][c].isCorrect = false;
      }
    }

    for (let r = 0; r < size; r++) {
      for (let c = 0; c < size; c++) {
        if (updated[r][c].type === 'bulb') {
          updated[r][c].isLit = true;
          const dirs = [[-1, 0], [1, 0], [0, -1], [0, 1]] as const;
          for (const [dr, dc] of dirs) {
            let nr = r + dr, nc = c + dc;
            while (nr >= 0 && nr < size && nc >= 0 && nc < size) {
              if (updated[nr][nc].type === 'black') break;
              if (updated[nr][nc].type === 'bulb') {
                updated[nr][nc].isIllegal = true;
                updated[r][c].isIllegal = true;
              }
              updated[nr][nc].isLit = true;
              nr += dr; nc += dc;
            }
          }
        }
      }
    }

    for (let r = 0; r < size; r++) {
      for (let c = 0; c < size; c++) {
        if (updated[r][c].type === 'black' && updated[r][c].number !== undefined) {
          let count = 0;
          const dirs = [[-1, 0], [1, 0], [0, -1], [0, 1]] as const;
          for (const [dr, dc] of dirs) {
            const nr = r + dr, nc = c + dc;
            if (nr >= 0 && nr < size && nc >= 0 && nc < size && updated[nr][nc].type === 'bulb') {
              count++;
            }
          }

          const req = updated[r][c].number!;
          if (count > req) {
            updated[r][c].hasError = true;
            updated[r][c].isCorrect = false;
          } else if (count === req) {
            updated[r][c].hasError = false;
            updated[r][c].isCorrect = true;
          } else {
            updated[r][c].hasError = false;
            updated[r][c].isCorrect = false;
          }
        }
      }
    }

    return updated;
  }, []);

  const initializeGame = useCallback(() => {
    const { puzzle, solution: sol, seed } = generateLightUpPuzzle(gridSize, difficulty);

    setGrid(puzzle);
    setSolution(sol);
    setCurrentSeed(seed);
    setHistory([]);
    setTimer(0);
    setIsRunning(true);
    setIsPaused(false);
    setHintsUsed(0);
    setIsComplete(false);
    setShowSettings(false);

    const state: GameState = {
      grid: puzzle,
      solution: sol,
      seed,
      gridSize,
      difficulty,
      timer: 0,
      hintsUsed: 0,
      isComplete: false,
      isPaused: false,
      lastSaved: Date.now()
    };

    try {
      const key = userId ? `lightup-game:${userId}` : 'lightup-game:guest';
      localStorage.setItem(key, JSON.stringify(state));
    } catch (e) {
      console.error('Save error:', e);
    }
  }, [gridSize, difficulty, userId]);

  useEffect(() => {
    if (hasLoadedRef.current) return;
    hasLoadedRef.current = true;

    const load = async () => {
      try {
        const key = userId ? `lightup-game:${userId}` : 'lightup-game:guest';
        const saved = localStorage.getItem(key);

        if (saved) {
          const state: GameState = JSON.parse(saved);
          setGrid(state.grid);
          setSolution(state.solution);
          setCurrentSeed(state.seed || '');
          setGridSize(state.gridSize);
          setDifficulty(state.difficulty);
          setTimer(state.timer);
          setHintsUsed(state.hintsUsed);
          setIsComplete(state.isComplete);
          setIsPaused(state.isPaused);
          setIsRunning(!state.isComplete && !state.isPaused);
        } else {
          initializeGame();
        }
      } catch (e) {
        console.error('Load error:', e);
        initializeGame();
      }
    };

    load();

    return () => {
      hasLoadedRef.current = false;
    };
  }, [userId, initializeGame]);

  useEffect(() => {
    if (grid.length > 0) {
      if (saveTimeoutRef.current) clearTimeout(saveTimeoutRef.current);

      saveTimeoutRef.current = setTimeout(() => {
        const state: GameState = {
          grid,
          solution,
          seed: currentSeed,
          gridSize,
          difficulty,
          timer,
          hintsUsed,
          isComplete,
          isPaused,
          lastSaved: Date.now()
        };

        try {
          const key = userId ? `lightup-game:${userId}` : 'lightup-game:guest';
          localStorage.setItem(key, JSON.stringify(state));
        } catch (e) {
          console.error('Save error:', e);
        }
      }, 1000);
    }
  }, [grid, solution, currentSeed, timer, hintsUsed, isComplete, isPaused, gridSize, difficulty, userId]);

  useEffect(() => {
    let interval: ReturnType<typeof setInterval>;
    if (isRunning && !isComplete && !isPaused) {
      interval = setInterval(() => setTimer(t => t + 1), 1000);
    }
    return () => clearInterval(interval);
  }, [isRunning, isComplete, isPaused]);

  const formatTime = (sec: number) => {
    const m = Math.floor(sec / 60);
    const s = sec % 60;
    return `${m.toString().padStart(2, '0')}:${s.toString().padStart(2, '0')}`;
  };

  const togglePause = () => {
    const newPaused = !isPaused;
    setIsPaused(newPaused);
    if (!newPaused && !isComplete) setIsRunning(true);
  };

  const handleCellClick = (r: number, c: number) => {
    if (isComplete || isPaused || grid[r][c].type === 'black') return;

    setHistory([...history, grid.map(row => row.map(cell => ({ ...cell })))]);

    const newGrid = grid.map(row => row.map(cell => ({ ...cell })));

    if (newGrid[r][c].type === 'bulb') {
      newGrid[r][c].type = 'empty';
    } else if (newGrid[r][c].type === 'empty') {
      newGrid[r][c].type = 'bulb';
    }

    const updated = updateGridLighting(newGrid);
    setGrid(updated);
    checkCompletion(updated);
  };

  const checkCompletion = (current: Cell[][]) => {
    for (let r = 0; r < current.length; r++) {
      for (let c = 0; c < current[r].length; c++) {
        if (current[r][c].type === 'empty' && !current[r][c].isLit) return;
        if (current[r][c].isIllegal) return;
        if (current[r][c].hasError) return;
      }
    }

    for (let r = 0; r < current.length; r++) {
      for (let c = 0; c < current[r].length; c++) {
        if (current[r][c].type === 'black' && current[r][c].number !== undefined) {
          let count = 0;
          const dirs = [[-1, 0], [1, 0], [0, -1], [0, 1]] as const;
          for (const [dr, dc] of dirs) {
            const nr = r + dr, nc = c + dc;
            if (nr >= 0 && nr < current.length && nc >= 0 && nc < current[0].length && current[nr][nc].type === 'bulb') {
              count++;
            }
          }
          if (count !== current[r][c].number) return;
        }
      }
    }

    setIsComplete(true);
    setIsRunning(false);
  };

  const handleUndo = () => {
    if (history.length === 0 || isComplete || isPaused) return;
    const prev = history[history.length - 1];
    setGrid(prev);
    setHistory(history.slice(0, -1));
  };

  const handleHint = () => {
    if (isComplete || isPaused || !solution.length) return;

    console.log('💡 [Hint] Comparing to solution...');

    const size = grid.length;

    // 1. First check for WRONG bulbs
    for (let r = 0; r < size; r++) {
      for (let c = 0; c < size; c++) {
        if (grid[r][c].type === 'bulb' && solution[r][c].type !== 'bulb') {
          console.log(`❌ Found incorrect bulb at (${r}, ${c})`);
          setHintMessage(`⚠️ You placed an incorrect bulb at row ${r + 1}, column ${c + 1}. Remove it first!`);
          setShowHintModal(true);
          setHintsUsed(h => h + 1);
          return;
        }
      }
    }

    // 2. No wrong bulbs - find next missing bulb and auto-place it
    for (let r = 0; r < size; r++) {
      for (let c = 0; c < size; c++) {
        if (solution[r][c].type === 'bulb' && grid[r][c].type !== 'bulb') {
          console.log(`✅ Placing bulb at (${r}, ${c})`);

          setHistory([...history, grid.map(row => row.map(cell => ({ ...cell })))]);
          const newGrid = grid.map(row => row.map(cell => ({ ...cell })));
          newGrid[r][c].type = 'bulb';
          const updated = updateGridLighting(newGrid);
          setGrid(updated);
          checkCompletion(updated);
          setHintsUsed(h => h + 1);
          return;
        }
      }
    }

    // 3. All bulbs placed correctly
    console.log('✨ All bulbs placed correctly!');
    setHintMessage('🎯 Perfect! All bulbs are in the correct positions!');
    setShowHintModal(true);
  };

  const copySeed = () => {
    try {
      if (navigator.clipboard && navigator.clipboard.writeText) {
        navigator.clipboard.writeText(currentSeed)
          .then(() => {
            setSeedCopied(true);
            setTimeout(() => setSeedCopied(false), 2000);
          })
          .catch(() => {
            fallbackCopy();
          });
      } else {
        fallbackCopy();
      }
    } catch {
      fallbackCopy();
    }
  };

  const fallbackCopy = () => {
    const textarea = document.createElement('textarea');
    textarea.value = currentSeed;
    textarea.style.position = 'fixed';
    textarea.style.opacity = '0';
    document.body.appendChild(textarea);
    textarea.select();

    try {
      document.execCommand('copy');
      setSeedCopied(true);
      setTimeout(() => setSeedCopied(false), 2000);
    } catch (e) {
      console.error('Copy failed:', e);
    } finally {
      document.body.removeChild(textarea);
    }
  };

  return (
    <div className={`min-h-screen pb-24 pt-20 transition-colors ${
      theme === 'dark' ? 'bg-[#0A0A0A]' : 'bg-white'
    }`}>
      <div className="w-full max-w-md mx-auto px-4 pt-6 space-y-4">
        <div className="flex items-end justify-between">
          <div>
            <h1 className={`text-3xl leading-tight ${theme === 'dark' ? 'text-white' : 'text-black'}`}>
              Light Up
            </h1>
            <p className={`text-sm ${theme === 'dark' ? 'text-zinc-500' : 'text-zinc-600'}`}>
              Illuminate the grid
            </p>
          </div>
          <div className={`text-right rounded-2xl px-4 py-3 border ${
            theme === 'dark' ? 'bg-zinc-900 border-zinc-800' : 'bg-zinc-50 border-zinc-200'
          }`}>
            <div className={`text-3xl font-mono ${theme === 'dark' ? 'text-white' : 'text-black'}`}>
              {formatTime(timer)}
            </div>
            <div className={`text-xs mt-1 ${theme === 'dark' ? 'text-zinc-500' : 'text-zinc-600'}`}>
              Hints: {hintsUsed}
            </div>
          </div>
        </div>

        <div className="flex items-center gap-2">
          <button
            onClick={togglePause}
            disabled={isComplete}
            className={`flex-1 py-4 rounded-2xl flex items-center justify-center gap-2 transition-all shadow-lg hover:shadow-xl hover:scale-[1.02] active:scale-[0.98] ${
              isPaused
                ? 'bg-gradient-to-br from-green-500 to-emerald-600 hover:from-green-600 hover:to-emerald-700'
                : 'bg-gradient-to-br from-amber-500 to-orange-600 hover:from-amber-600 hover:to-orange-700'
            } text-white ${isComplete ? 'opacity-50 cursor-not-allowed' : ''}`}
          >
            {isPaused ? (
              <>
                <Play className="w-5 h-5" />
                Resume Game
              </>
            ) : (
              <>
                <Pause className="w-5 h-5" />
                Pause Game
              </>
            )}
          </button>
          <button
            onClick={() => setShowSettings(true)}
            className={`p-4 rounded-2xl border transition-all hover:scale-105 active:scale-95 shadow-lg ${
              theme === 'dark'
                ? 'bg-zinc-900 border-zinc-800 hover:bg-zinc-800'
                : 'bg-zinc-50 border-zinc-200 hover:bg-zinc-100'
            }`}
          >
            <Settings className={`w-6 h-6 ${theme === 'dark' ? 'text-zinc-400' : 'text-zinc-600'}`} />
          </button>
        </div>
      </div>

      <div className="w-full max-w-md mx-auto px-4 space-y-6 mt-6">
        {isComplete && (
          <div className={`rounded-2xl p-5 border ${
            theme === 'dark'
              ? 'bg-gradient-to-br from-green-900/20 to-emerald-900/20 border-green-700'
              : 'bg-gradient-to-br from-green-50 to-emerald-50 border-green-300'
          }`}>
            <h2 className={`text-2xl text-center mb-2 ${
              theme === 'dark' ? 'text-green-400' : 'text-green-600'
            }`}>
              💡 Brilliant!
            </h2>
            <p className={`text-center text-sm ${
              theme === 'dark' ? 'text-zinc-400' : 'text-zinc-600'
            }`}>
              Completed in {formatTime(timer)} with {hintsUsed} hints
            </p>
          </div>
        )}

        <div className={`rounded-2xl p-4 border ${
          theme === 'dark'
            ? 'bg-yellow-900/20 border-yellow-800'
            : 'bg-yellow-50 border-yellow-200'
        }`}>
          <p className={`text-sm ${
            theme === 'dark' ? 'text-yellow-300' : 'text-yellow-700'
          }`}>
            Place light bulbs (💡) to illuminate all cells. Numbers show how many bulbs must touch that black cell. Bulbs can't see each other!
          </p>
        </div>

        <div className={`rounded-2xl p-3 border-2 shadow-2xl relative ${
          theme === 'dark'
            ? 'bg-zinc-900 border-yellow-500/50'
            : 'bg-white border-yellow-500'
        }`}>
          {isPaused && (
            <div className="absolute inset-0 bg-black/80 backdrop-blur-md rounded-2xl z-10 flex items-center justify-center">
              <div className="text-center">
                <Pause className={`w-16 h-16 mx-auto mb-4 ${
                  theme === 'dark' ? 'text-amber-400' : 'text-amber-500'
                }`} />
                <p className="text-xl text-white">Game Paused</p>
              </div>
            </div>
          )}

          <div
            className="grid gap-1"
            style={{ gridTemplateColumns: `repeat(${grid.length > 0 ? grid[0].length : gridSize}, minmax(0, 1fr))` }}
          >
            {grid.map((row, i) =>
              row.map((cell, j) => (
                <div
                  key={`${i}-${j}`}
                  onClick={() => handleCellClick(i, j)}
                  className={`aspect-square flex items-center justify-center cursor-pointer transition-all duration-200 rounded-lg border-2 ${
                    cell.type === 'black'
                      ? cell.hasError
                        ? 'bg-red-900 border-red-700 cursor-default'
                        : cell.isCorrect
                        ? 'bg-green-900 border-green-700 cursor-default'
                        : theme === 'dark'
                        ? 'bg-zinc-800 border-zinc-700 cursor-default'
                        : 'bg-zinc-900 border-zinc-800 cursor-default'
                      : cell.type === 'bulb'
                      ? cell.isIllegal
                        ? 'bg-red-500/40 border-red-400 shadow-lg shadow-red-500/50'
                        : 'bg-yellow-400 border-yellow-500 shadow-lg shadow-yellow-500/50'
                      : cell.isLit
                      ? theme === 'dark'
                        ? 'bg-yellow-900/30 border-yellow-700/50 hover:bg-yellow-900/40'
                        : 'bg-yellow-100 border-yellow-300 hover:bg-yellow-200'
                      : theme === 'dark'
                      ? 'bg-zinc-800 border-zinc-700 hover:bg-zinc-700'
                      : 'bg-zinc-50 border-zinc-300 hover:bg-zinc-100'
                  }`}
                >
                  {cell.type === 'bulb' && (
                    <Lightbulb className={`w-6 h-6 ${
                      cell.isIllegal ? 'text-red-100' : 'text-zinc-900'
                    }`} />
                  )}
                  {cell.type === 'black' && cell.number !== undefined && (
                    <span className={`text-xl font-bold ${
                      cell.hasError ? 'text-red-200' : cell.isCorrect ? 'text-green-200' : 'text-white'
                    }`}>
                      {cell.number}
                    </span>
                  )}
                </div>
              ))
            )}
          </div>
        </div>

        <div className="grid grid-cols-2 gap-2">
          <button
            onClick={handleUndo}
            disabled={history.length === 0 || isPaused}
            className={`flex flex-col items-center justify-center gap-2 p-4 rounded-2xl border transition-all ${
              history.length === 0 || isPaused
                ? theme === 'dark'
                  ? 'bg-zinc-900/50 border-zinc-800 opacity-40'
                  : 'bg-zinc-100 border-zinc-200 opacity-40'
                : theme === 'dark'
                ? 'bg-zinc-900 border-zinc-800 hover:bg-zinc-800 active:scale-95'
                : 'bg-zinc-50 border-zinc-200 hover:bg-zinc-100 active:scale-95'
            }`}
          >
            <Undo className={`w-6 h-6 ${theme === 'dark' ? 'text-zinc-400' : 'text-zinc-600'}`} />
            <span className={`text-xs ${theme === 'dark' ? 'text-zinc-500' : 'text-zinc-600'}`}>
              Undo
            </span>
          </button>

          <button
            onClick={handleHint}
            disabled={isPaused || isComplete}
            className={`flex flex-col items-center justify-center gap-2 p-4 rounded-2xl border transition-all ${
              isPaused || isComplete
                ? theme === 'dark'
                  ? 'bg-zinc-900/50 border-zinc-800 opacity-40'
                  : 'bg-zinc-100 border-zinc-200 opacity-40'
                : theme === 'dark'
                ? 'bg-zinc-900 border-zinc-800 hover:bg-zinc-800 active:scale-95'
                : 'bg-zinc-50 border-zinc-200 hover:bg-zinc-100 active:scale-95'
            }`}
          >
            <Lightbulb className={`w-6 h-6 ${theme === 'dark' ? 'text-zinc-400' : 'text-zinc-600'}`} />
            <span className={`text-xs ${theme === 'dark' ? 'text-zinc-500' : 'text-zinc-600'}`}>
              Hint
            </span>
          </button>
        </div>
      </div>

      {/* Hint Modal */}
      {showHintModal && (
        <div
          className="fixed inset-0 bg-black/60 backdrop-blur-sm flex items-center justify-center z-50 px-4"
          onClick={() => setShowHintModal(false)}
        >
          <div
            className={`rounded-3xl p-6 w-full max-w-sm shadow-2xl border-2 ${
              theme === 'dark'
                ? 'bg-zinc-900 border-red-500/50'
                : 'bg-white border-red-500'
            }`}
            onClick={(e) => e.stopPropagation()}
          >
            <div className="text-center">
              <AlertTriangle className={`w-16 h-16 mx-auto mb-4 ${
                theme === 'dark' ? 'text-red-400' : 'text-red-500'
              }`} />
              <h3 className={`text-xl mb-3 ${theme === 'dark' ? 'text-white' : 'text-black'}`}>
                Incorrect Bulbs
              </h3>
              <p className={`text-sm mb-6 ${theme === 'dark' ? 'text-zinc-400' : 'text-zinc-600'}`}>
                {hintMessage}
              </p>
              <button
                onClick={() => setShowHintModal(false)}
                className="w-full bg-gradient-to-br from-red-500 to-red-600 hover:from-red-600 hover:to-red-700 text-white py-3 rounded-xl transition-all"
              >
                Got it
              </button>
            </div>
          </div>
        </div>
      )}

      {/* Settings Modal */}
      {showSettings && (
        <div
          className="fixed inset-0 bg-black/60 backdrop-blur-sm flex items-center justify-center z-50 px-4"
          onClick={() => setShowSettings(false)}
        >
          <div
            className={`rounded-3xl p-6 w-full max-w-sm shadow-2xl border-2 ${
              theme === 'dark'
                ? 'bg-zinc-900 border-yellow-500/50'
                : 'bg-white border-yellow-500'
            }`}
            onClick={(e) => e.stopPropagation()}
          >
            <div className="flex items-center justify-between mb-6">
              <h3 className={`text-2xl ${theme === 'dark' ? 'text-white' : 'text-black'}`}>
                Settings
              </h3>
              <button
                onClick={() => setShowSettings(false)}
                className={`p-2 rounded-xl transition-colors ${
                  theme === 'dark'
                    ? 'hover:bg-zinc-800 text-zinc-400'
                    : 'hover:bg-zinc-100 text-zinc-600'
                }`}
              >
                <X className="w-5 h-5" />
              </button>
            </div>

            <div className="space-y-4">
              {/* Seed Display */}
              {currentSeed && (
                <div>
                  <label className={`text-sm mb-2 block ${
                    theme === 'dark' ? 'text-zinc-400' : 'text-zinc-600'
                  }`}>
                    Game Seed
                  </label>
                  <div className={`flex items-center gap-2 p-3 rounded-xl border ${
                    theme === 'dark'
                      ? 'bg-zinc-800 border-zinc-700'
                      : 'bg-zinc-50 border-zinc-200'
                  }`}>
                    <code className={`flex-1 text-xs font-mono overflow-x-auto ${
                      theme === 'dark' ? 'text-zinc-300' : 'text-zinc-700'
                    }`}>
                      {currentSeed}
                    </code>
                    <button
                      onClick={copySeed}
                      className={`p-2 rounded-lg transition-all ${
                        seedCopied
                          ? 'bg-green-500 text-white'
                          : theme === 'dark'
                          ? 'hover:bg-zinc-700 text-zinc-400'
                          : 'hover:bg-zinc-200 text-zinc-600'
                      }`}
                    >
                      {seedCopied ? <Check className="w-4 h-4" /> : <Copy className="w-4 h-4" />}
                    </button>
                  </div>
                </div>
              )}

              <div>
                <label className={`text-sm mb-2 block ${
                  theme === 'dark' ? 'text-zinc-400' : 'text-zinc-600'
                }`}>
                  Grid Size
                </label>
                <div className="grid grid-cols-3 gap-2">
                  {[7, 10, 14].map(size => (
                    <button
                      key={size}
                      onClick={() => {
                        if (size !== gridSize) {
                          setGridSize(size);
                          setShowSettings(false);
                          setTimeout(() => {
                            const { puzzle, solution: sol, seed } = generateLightUpPuzzle(size, difficulty);
                            setGrid(puzzle);
                            setSolution(sol);
                            setCurrentSeed(seed);
                            setHistory([]);
                            setTimer(0);
                            setHintsUsed(0);
                            setIsComplete(false);
                            setIsPaused(false);
                            setIsRunning(true);
                          }, 50);
                        }
                      }}
                      className={`py-3 rounded-xl text-sm transition-all ${
                        gridSize === size
                          ? 'bg-gradient-to-br from-yellow-500 to-orange-600 text-white shadow-lg scale-105'
                          : theme === 'dark'
                          ? 'bg-zinc-800 border border-zinc-700 text-zinc-400 hover:text-white'
                          : 'bg-zinc-100 border border-zinc-200 text-zinc-600 hover:text-black'
                      }`}
                    >
                      {size}×{size}
                    </button>
                  ))}
                </div>
              </div>

              <div>
                <label className={`text-sm mb-2 block ${
                  theme === 'dark' ? 'text-zinc-400' : 'text-zinc-600'
                }`}>
                  Difficulty
                </label>
                <div className="grid grid-cols-3 gap-2">
                  {(['easy', 'tricky', 'hard'] as Difficulty[]).map(diff => (
                    <button
                      key={diff}
                      onClick={() => {
                        setDifficulty(diff);
                        setShowSettings(false);

                        const { puzzle, solution: sol, seed } = generateLightUpPuzzle(gridSize, diff);
                        setGrid(puzzle);
                        setSolution(sol);
                        setCurrentSeed(seed);
                        setHistory([]);
                        setTimer(0);
                        setHintsUsed(0);
                        setIsComplete(false);
                        setIsPaused(false);
                        setIsRunning(true);
                      }}
                      className={`py-3 rounded-xl text-sm transition-all capitalize ${
                        difficulty === diff
                          ? 'bg-gradient-to-br from-yellow-500 to-orange-600 text-white shadow-lg scale-105'
                          : theme === 'dark'
                          ? 'bg-zinc-800 border border-zinc-700 text-zinc-400 hover:text-white'
                          : 'bg-zinc-100 border border-zinc-200 text-zinc-600 hover:text-black'
                      }`}
                    >
                      {diff}
                    </button>
                  ))}
                </div>
              </div>

              <button
                onClick={initializeGame}
                className="w-full bg-gradient-to-br from-yellow-500 to-orange-600 hover:from-yellow-600 hover:to-orange-700 text-white py-4 rounded-2xl flex items-center justify-center gap-2 transition-all shadow-lg hover:shadow-xl hover:scale-[1.02] active:scale-[0.98]"
              >
                <RotateCcw className="w-5 h-5" />
                New Game
              </button>
            </div>
          </div>
        </div>
      )}
    </div>
  );
}
