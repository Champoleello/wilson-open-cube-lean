# Lean formalization of Theorem 1 and Corollary 5

Companion code for *The weak-coupling Wilson transfer on growing open SU(2) cubes: an improved sufficient window for the joint limit*, by Andrea Lelio Ciampolillo.

## What is verified

| Paper | Lean | File |
|---|---|---|
| Theorem 1, bound (1) | `P4.formula_one_op` (operator norm), `P4.formula_one_KG` (bilinear form) | `FormulaOneOp.lean`, `Kernel.lean` |
| Theorem 1, limit (2) | `P4.formula_two_eig` | `Eigen.lean` |
| Corollary 5 | `P4.corollary_five` | `CorFive.lean`, `LowMode.lean` |

There are no additional hypotheses and no `sorry`. The listed statements depend only on `propext`, `Classical.choice` and `Quot.sound` (see `logs/axioms.txt`).

## What is not

- The formal proofs differ in places from the written ones, so the written argument is not itself verified.
- Not formalized: that the transfer is a positive contraction, the complete list of curl eigenvalues, the ℓ² estimate on the group in Lemma 2, and the remark that the observable is not local.
- SU(2) is taken to be the group of unit quaternions, and function spaces are real.
- The statements are asymptotic. They concern an ultraweak joint limit with free boundary and a finite-size gap. This is not a proof of the Yang–Mills mass gap.

## Build

Lean 4.32.0 and Mathlib at revision `81a5d257`, as pinned in `lean-toolchain`, `lakefile.toml` and `lake-manifest.json`.

```sh
lake exe cache get   # optional, downloads compiled Mathlib
lake build
lake env lean Axioms.lean
```

The scripts in `checks/` are separate numerical comparisons of the definitions. They prove nothing.

## Provenance

The code was written by AI (Claude) under the author's direction. A separate AI session compared the statements with the paper and recompiled the 47 modules. No expert has reviewed the code. No license has been assigned yet.
