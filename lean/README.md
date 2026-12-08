# Lean 4 formalization

Lean 4.36.0, Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` (pinned in `lake-manifest.json`).

## Main statements

In [`Perko/Paper.lean`](Perko/Paper.lean):

| Declaration | Paper |
|---|---|
| `Perko.theorem1_1 : Perko.PerkoConjecture` | Theorem 1.1 |
| `Perko.limitCycles_encard_le_two` | Theorem 1.1, stated as `Set.encard ≤ 2` |
| `Perko.Standard.theorem6_1` (in `StandardMultiplier.lean`) | Theorem 6.1; also gives the derivative of the return map, `exp ∮ b > 1` |
| `Perko.theorem6_2` | Theorem 6.2 |
| `Perko.sharpness` | some bounded quadratic system has exactly two limit cycles |

The definitions used in these statements are in [`Perko/Dynamics.lean`](Perko/Dynamics.lean):

- **System:** a planar vector field whose components are real polynomials of degree at most two, with at least one nonzero quadratic coefficient.
- **Bounded:** from every initial point there is a solution on `[0, ∞)`, and every such solution is bounded.
- **Periodic orbit:** the image of a nonconstant periodic solution.
- **Limit cycle:** a periodic orbit that has an open neighbourhood containing no other periodic orbit.
- **Counting:** limit cycles are counted as subsets of the plane.

All five declarations depend only on the axioms `propext`, `Classical.choice` and `Quot.sound`. The results of Dickson–Perko and Coll–Gasull–Llibre are not assumed. The parts that are used are proved in `DP*.lean`, `NormalForms.lean`, `CGLRE*.lean` and `External.lean`.

## Where the sections of the paper are

| Paper | Lean modules |
|---|---|
| §2 reduction | `DPAssembly`, `External`, `NormalForms`, `TimeChange`, `Barrier`, `EdgeCases` |
| §3 (Lemmas 3.1–3.3) | `Dulac`, `OneRoot`, `AllPeriodicOneRoot`, `ZhangRE*`, `CoppelRECase9` |
| §4 (case k<0) | `Geometry`, `EqualLevel`, `NoUpperCycle`, `Transport` |
| §5 half-orbits | `MatchingGeometry`, `ScalarMatches`, `QuadraticModel`, `FitTransport`, `FitAxisSigns`, `FixedTopIntercept` |
| §6 (Theorems 6.1, 6.2, Prop. 6.4) | `Residues`, `InterceptWeight`, `LargeB`, `LargeBUniqueness`, `SmallBOne`, `StandardMultiplier`, `StandardAxisCount`, `FiniteCapCount`, `CanonicalWitnessAssembly` |
| §7 twelve cases | `Cases`, `Coordinates`, `ChartCycles`, `Main` |
| sharpness | `Sharpness`, `SharpnessPolynomial`, `SharpnessTrapping`, `SharpnessWells`, `SharpnessIsolation` |

## Differences from the paper

The main statements above are formalized as stated. Some intermediate results are formalized only in the form the proof needs, or by a different argument:

- **Dickson–Perko and Coll–Gasull–Llibre:** only the parts that are used are proved. For Dickson–Perko this is the direction "bounded ⇒ one of the normal forms"; for Coll–Gasull–Llibre Thm C(i) it is the count (at most one limit cycle), without hyperbolicity.
- **Lemma 3.2:** proved on a half-line, which is the case used.
- **Lemma 3.3:** replaced by a ratio-threshold criterion and a direct argument for case 9.
- **Section 5 and Proposition 6.4:** proved for the actual rational standard fields, with analytic profiles, rather than for general low-regularity profiles.
- **Cases 3, 7, 11 and 12 of Section 7:** isolated periodic orbits are counted.
- **End of Section 7:** the statement that all periodic orbits number at most two under the standing assumptions is not formalized; only the bound on limit cycles is.

## Build and check

Requires `elan` and Python 3.

```sh
python3 scripts/fetch_dependencies.py   # TuriMath sources at pinned commits, into .upstream/
lake exe cache get                      # prebuilt Mathlib
python3 scripts/verify.py               # source scan, lake build, axiom audit
python3 scripts/verify.py --fresh       # additionally replay every declaration, Mathlib included
```

What `scripts/verify.py` does:

1. Scans `Perko/`, `OAI/`, `.upstream/` and `validation/` with comments, strings and character literals removed. It rejects:
   - `sorry`, `admit`, `axiom`, `opaque`;
   - `unsafe`, `partial`, `native_decide`, `implemented_by`, `extern`;
   - kernel and `debug` options;
   - metaprogramming commands such as `run_cmd`, `elab`, `syntax` and `initialize`;
   - `addDecl`, `Environment`, and `import Lean`.

   The only macro allowed is the tactic abbreviation `expand_coeff`.
2. Runs `lake build`.
3. Runs `validation/Audit.lean`, which checks the axioms of every public `Perko` theorem.
4. Runs `validation/AdmissionDependencies.lean`.
5. With `--fresh`, additionally runs `leanchecker --fresh Perko.Paper`.

Further checks, run with `lake env lean <file>`:

- [`validation/IndependentStatement.lean`](validation/IndependentStatement.lean) restates Theorem 1.1 with Mathlib notions only and closes it with `Perko.limitCycles_encard_le_two`.
- [`validation/SharpnessStatement.lean`](validation/SharpnessStatement.lean) prints the definitions with explicit instances. It also restates the sharpness example with Mathlib-only predicates and explicit coefficients: ẋ = −x + by + y², ẏ = x + ey − xy + cy², with b = −143/120 + 2⁻¹²⁰, e = 1 − 2⁻¹²⁰, c = 15/16 + 2⁻¹²⁰.
- [`validation/FinalClaimsAudit.lean`](validation/FinalClaimsAudit.lean) prints the types and axioms of the main declarations.
- `bash validation/replay-local-oleans.sh <modules>` replays modules with `leanchecker`.

These checks were run on 2026-12-08. The build, the axiom audit and the kernel replays were reproduced on a second machine, where the closure of the four main statements was also checked by the independent type checker `nanoda` (68,848 declarations, no errors).

## Third-party code

- **`OAI/`:** 78 modules from [openai/math](https://github.com/openai/math/tree/231fff3d84657fd4e36282e32c099d048bbe6b68/lean/OAI/Analysis/LienardCycles), Apache License 2.0 ([`OAI/LICENSE`](OAI/LICENSE)). The changes made here are described in [`OAI/PROVENANCE.md`](OAI/PROVENANCE.md).
- **TuriMath:** the Bendixson–Dulac and Poincaré–Bendixson theorems come from [TuriMath/bendixson-dulac-theorem](https://github.com/TuriMath/bendixson-dulac-theorem/tree/16f0d4e2853f3ed7ef721aabbc8f2bb8b5183ef3) and [TuriMath/poincare-bendixson-theorem](https://github.com/TuriMath/poincare-bendixson-theorem/tree/4f1aacd162dc712ef54a9630d6b67cd0d92d9360). They are not included in this repository. `scripts/fetch_dependencies.py` downloads them at the pinned commits. Both repositories contain the same Jordan curve modules, and the script makes them share one copy by changing one import line.
