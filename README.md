# Bounded quadratic systems have at most two limit cycles

Xulei Sun, Siyan Li, Xilin Xia

A planar quadratic system is called bounded if every positive semi-orbit is bounded.
Perko conjectured that a bounded quadratic system has at most two limit cycles. The paper
proves this conjecture. The bound is sharp.

## Contents

| Path | Content |
|---|---|
| [`paper/main.pdf`](paper/main.pdf) | The paper |
| [`paper/src/`](paper/src/) | LaTeX source (`main.tex` includes the sections) |
| [`paper/anc/verify.py`](paper/anc/verify.py) | Exact algebraic checks listed in Appendix A |
| [`lean/`](lean/) | Lean 4 formalization of Theorem 1.1, Theorems 6.1 and 6.2, and sharpness |

## Algebraic checks

The script uses SymPy with exact rational arithmetic. It must not be run with `-O`.

```sh
pip install sympy
python -B paper/anc/verify.py
```

It prints one line per group of checks and stops with an error if a check fails. It takes
about one minute.

## Lean formalization

Lean 4.36.0, Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The main statement is
`Perko.theorem1_1 : Perko.PerkoConjecture` in [`lean/Perko/Paper.lean`](lean/Perko/Paper.lean).
The definitions it uses (quadratic system, bounded, periodic orbit, limit cycle) are in
[`lean/Perko/Dynamics.lean`](lean/Perko/Dynamics.lean). The four main statements depend only
on the axioms `propext`, `Classical.choice` and `Quot.sound`.

Build and check (needs `elan` and Python 3):

```sh
cd lean
python3 scripts/fetch_dependencies.py   # pinned TuriMath sources, see below
lake exe cache get                      # prebuilt Mathlib
python3 scripts/verify.py               # source scan, lake build, axiom audit
python3 scripts/verify.py --fresh       # additionally replays every declaration, Mathlib included
```

See [`lean/README.md`](lean/README.md) for the definitions, a map from the sections of the paper to
the Lean modules, the places where the Lean version is a special case or uses a different argument,
and the checks that were run.

### Third-party code

- [`lean/OAI/`](lean/OAI/) contains 78 modules from [openai/math](https://github.com/openai/math)
  (commit `231fff3d`), Apache License 2.0; see [`lean/OAI/LICENSE`](lean/OAI/LICENSE) and
  [`lean/OAI/PROVENANCE.md`](lean/OAI/PROVENANCE.md).
- The Bendixson–Dulac and Poincaré–Bendixson theorems come from the TuriMath repositories
  [bendixson-dulac-theorem](https://github.com/TuriMath/bendixson-dulac-theorem/tree/16f0d4e2853f3ed7ef721aabbc8f2bb8b5183ef3)
  and [poincare-bendixson-theorem](https://github.com/TuriMath/poincare-bendixson-theorem/tree/4f1aacd162dc712ef54a9630d6b67cd0d92d9360).
  They are not included here; `scripts/fetch_dependencies.py` downloads them at the pinned commits.

## License

- Code (`lean/`, `paper/anc/`): Apache License 2.0, see [`LICENSE`](LICENSE).
  Copyright 2026 Xulei Sun, Siyan Li, Xilin Xia. The modules in `lean/OAI/` come from
  openai/math and remain under its Apache License 2.0; the changes made here are listed in
  [`lean/OAI/PROVENANCE.md`](lean/OAI/PROVENANCE.md).
- Paper (`paper/main.pdf`, `paper/src/`): Creative Commons Attribution 4.0 International
  (CC BY 4.0), see [`paper/LICENSE`](paper/LICENSE).
