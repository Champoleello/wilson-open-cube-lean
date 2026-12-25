# The weak-coupling Wilson transfer on growing open SU(2) cubes

*An improved sufficient window for the joint limit*

Andrea Lelio Ciampolillo · 1.0.0 · Lean 4 code and preprint manuscript · December 2026

Archived on Zenodo: [doi:10.5281/zenodo.25634926](https://doi.org/10.5281/zenodo.25634926) (version 1.0.0). The DOI for all versions is [10.5281/zenodo.25634925](https://doi.org/10.5281/zenodo.25634925).

[Paper](paper/p4.pdf) · [LaTeX](paper/p4.tex) · [Citation](CITATION.cff) · [Licenses](NOTICE)

## Result

The spatial graph is a cube with (m+1)³ vertices and free boundary. The Wilson coefficient β is shared by the spatial and temporal plaquettes, and Gauss invariance is imposed at every vertex.

For β ≥ m¹⁰ and m large, the operator-norm distance between the Wilson transfer and a Gaussian transfer, divided by the top Gaussian eigenvalue, is at most C m⁴/√β plus a remainder superpolynomially small in m. Along β/m¹⁰ → ∞ with m → ∞, the first excitation energy in lattice units is 4 arsinh(√2 sin(π/(2(m+1)))) + o(1/m). The first singlet band keeps rank six, and a bounded gauge-invariant function has limiting squared projection 3/64 on it.

**This is not a proof of the Yang–Mills mass gap.** The limit is ultraweak and the boundary is free. The gap closes like 1/m and is a finite-size effect. Nothing is shown at logarithmic tuning or on periodic boxes.

## What is new and what is not

- The fixed-cube asymptotic is due to Bhattacharjee and collaborators (Theorem A10 in version 2 of their preprint, Theorem A9 in [version 4](https://doi.org/10.20944/preprints202611.1282.v4) and [version 5](https://doi.org/10.20944/preprints202611.1282.v5)).
- A joint limit on growing open cubes, with the same leading gap, was obtained earlier in [open-box.md](https://github.com/nihilist-narwhal/yang-mills/blob/59c70c78b23b2ff78afe2571e5dcda1a986dd7ff/open-box.md) (nihilist-narwhal, 17 December 2026) for β growing faster than m¹⁶ log³β. That note has priority for the joint limit. We read it on 22 December 2026 and did not independently verify its proof. Its repository was no longer publicly accessible on 23 December 2026, so the link may not work and the comparison rests on our reading.
- The contribution proposed here is the error m⁴/√β, which relaxes the sufficient window to β/m¹⁰ → ∞, together with the band statement and the value 3/64 in the joint limit. We have not found these elsewhere, which is not a proof of novelty. If β exceeds every power of m, the earlier bound may be the smaller one.
- The exponent ten is a sufficient condition, with no claim of optimality. The constants are not explicit.
- The general scheme was used earlier for a different geometry in the [open Wilson tube study](https://rstation.ai/problems/yang_mills/papers/9).

## What is verified in Lean

| Paper | Lean | File in `P4Uniform/` |
|---|---|---|
| Theorem 1, bound (1) | `P4.formula_one_op` (operator norm), `P4.formula_one_KG` (bilinear form) | `FormulaOneOp.lean`, `Kernel.lean` |
| Theorem 1, limit (2) | `P4.formula_two_eig` | `Eigen.lean` |
| Corollary 5 | `P4.corollary_five` | `CorFive.lean`, `LowMode.lean` |

There are no additional hypotheses and no `sorry`. The listed statements depend only on `propext`, `Classical.choice` and `Quot.sound` (see [logs/axioms.txt](logs/axioms.txt)).

Limits of this verification:

- The formal proofs differ in places from the written ones, so the written argument is not itself verified.
- Not formalized: that the transfer is a positive contraction, the complete list of curl eigenvalues, the ℓ² estimate on the group in Lemma 2, and the remark that the observable is not local.
- SU(2) is taken to be the group of unit quaternions, and function spaces are real.
- The statements are asymptotic and give no information for a given cube.
- Lean does not certify that the formal statements express the intended mathematics, nor the novelty of the result.

## Build

Lean 4.32.0 and Mathlib at revision `81a5d257`, as pinned in `lean-toolchain`, `lakefile.toml` and `lake-manifest.json`.

```sh
lake exe cache get   # optional, downloads compiled Mathlib
lake build
lake env lean Axioms.lean
```

## Numerical checks

The scripts in `checks/` are finite algebra and floating-point comparisons. They prove nothing about the asymptotic inequalities.

```sh
python3 checks/check_cubic.py      # standard library, expected output in checks/p4-cubic.txt
python3 checks/check_geometry.py   # needs NumPy, one recorded run in checks/p4-check.txt
```

The last digits of the second output may vary. `fedelta.py` and `fedelta_wilson.py` compare the Lean definitions with the paper numerically.

## Use of generative AI and status

AI use in this work is substantial and affects every part of it. The proofs, the Lean code, the scripts and the text were produced with generative AI systems (Astra 6.3 and Claude Opus 5.6) under the author's direction. OpenAI Codex assisted with the reorganization of the proof, literature comparison, scripts and drafting. The Lean code was written by Claude. A separate Claude session compared the formal statements with the paper and recompiled the 47 modules.

The author is an undergraduate physics student at the University of Turin and not a specialist in this field. The author managed the AI systems, directed them where possible, and checked the output by comparing them with one another and rereading the steps. The AI systems are not authors. The author takes responsibility for the content.

No expert has reviewed the manuscript or the code, and there has been no peer review.

## Licenses

Software: [Apache-2.0](LICENSE). Manuscript in `paper/`: [CC BY 4.0](paper/LICENSE). See [NOTICE](NOTICE).
