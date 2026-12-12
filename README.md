# Lean 4 Structural Reductions and Drift Obstructions for Althöfer's 3n±1 Game and Stochastic ± Collatz Variant

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25120759.svg)](https://doi.org/10.5281/zenodo.25120759)
[![License: MIT](https://img.shields.io/badge/Code%20License-MIT-blue.svg)](LICENSE)
[![Lean 4](https://img.shields.io/badge/Lean%204-v4.33.1-4B5563)](https://lean-lang.org/)
[![ORCID](https://img.shields.io/badge/ORCID-0009--0002--0915--1481-A6CE39)](https://orcid.org/0009-0002-0915-1481)

**Author:** Yuanhongde Wang (ORCID: [0009-0002-0915-1481](https://orcid.org/0009-0002-0915-1481))

## Summary of Results

This repository provides Lean 4 kernel-verified structural theorems and obstruction proofs for two open Collatz-type problems posed by Ingo Althöfer: (1) the two-player optimal-play $3n\pm 1$ game (`odd(3n+1)` vs `odd(3n-1)`, reaching $1$ wins), and (2) the fair-coin stochastic $3n\pm 1$ Markov chain (almost-sure absorption at $1$).

All **4 Lean 4 files** compile cleanly against Lean `v4.33.1` + Mathlib `v4.33.1` with **0 `sorry`**, **0 `native_decide`**, and all **78 `#print axioms` reports** depending strictly on `[propext, Classical.choice, Quot.sound]`:

| File | Formalized Content |
|---|---|
| [`lean/Game.lean`](lean/Game.lean) | Proves a drawing contraction is available within 22 moves under contraction-first play (`no_run_22`, `drawing_segment`), exact reduction of `D = ∅` to certified segments (`all_decided_iff`), minimal-draw sieve excluding 416/1,152 odd classes mod 2,304 (`minimal_sieve`, `sieve_count`), and finite-horizon local draw colorings on $1 + 2^M u$ (`Horizon.finite_obstruction`). |
| [`lean/Barrier.lean`](lean/Barrier.lean) | Proves 6 exact outcome equalities (`32t ± 1 ↔ 36t ± 1`, `32t ± 9 ↔ 18t ± 5`, `128t ± 51 ↔ 72t ± 29`), rules out eventual periodicity of `P`/`N` (`no_eventual_period`), proves `P` and `N` occur arbitrarily far out in $1 \bmod m$ for every modulus $m$, and verifies the 416/1,152 least-draw sieve (`banned_count`). |
| [`lean/Obstruction.lean`](lean/Obstruction.lean) | Proves that for the stochastic $3n\pm 1$ chain, **every** fixed-horizon ($m \ge 1$) dyadic-weighted power or log Foster–Lyapunov drift fails on arbitrarily large odd starts $n = 1 + 2^{K+1}4^m t$, with exact homogeneous comparison factor $\left(\frac{(3/2)^\alpha + (3/4)^\alpha}{2}\right)^m > 1$ for every $\alpha > 0$ (`no_power_drift`, `no_log_drift`, `no_two_valuation_drift`). |
| [`lean/Stop.lean`](lean/Stop.lean) | Proves that **both** the first exit from $1 \bmod 4$ and the first return to $3 \bmod 4$ have unbounded positive expected log increments and unbounded expected ratios for every positive power (`log_exit_obstruction`, `log_return_obstruction`, `power_exit_obstruction`, `power_return_obstruction`), along with a conditional additive Foster theorem (`foster_return`) and finite-test equivalence (`finite_test_iff`). |

## Scope & Transparency Disclosure
- **Open Status:** Both full conjectures ($D = \emptyset$ for the optimal-play game, and almost-sure absorption at $1$ for the stochastic chain) remain open.
- **AI-Assisted Workflow:** Developed with AI-assisted mathematical exploration and Lean 4 formalization. Independent peer review and issue reports are warmly welcome.

## Reproduction
```bash
# With a Lean v4.33.1 + Mathlib checkout:
for f in lean/Game.lean lean/Barrier.lean lean/Obstruction.lean lean/Stop.lean; do
  LEAN_NUM_THREADS=2 lake --dir /path/to/mathlib-v4.33.1 env lean "$f"
done
```
