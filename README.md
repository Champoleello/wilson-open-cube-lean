# The weak-coupling Wilson transfer on growing open SU(2) cubes

*Version 2: comparison in transverse gauge for β ≫ m⁴*

Andrea Lelio Ciampolillo · 2.0.0 · Lean 4 code and preprint manuscripts · December 2026

Archived on Zenodo: [doi:10.5281/zenodo.25634925](https://doi.org/10.5281/zenodo.25634925) (all versions). Version 1.0.0 is [10.5281/zenodo.25634926](https://doi.org/10.5281/zenodo.25634926).

[Paper, version 2](paper/p4-v2.pdf) ([LaTeX](paper/p4-v2.tex)) · [Paper, version 1](paper/p4.pdf) ([LaTeX](paper/p4.tex)) · [Citation](CITATION.cff) · [Licenses](NOTICE)

## Result

The spatial graph is a cube with (m+1)³ vertices and free boundary. The Wilson coefficient β is shared by the spatial and temporal plaquettes, and Gauss invariance is imposed at every vertex. The first excitation energy in lattice units is 4 arsinh(√2 sin(π/(2(m+1)))) + o(1/m), the first singlet band keeps rank six, and a bounded gauge-invariant function has limiting squared projection 3/64 on it.

| Window, as m → ∞ | Where | Status |
|---|---|---|
| β/m¹⁰ → ∞ | version 1, `paper/p4.pdf` | verified in Lean |
| β/m⁴ → ∞, with error O(m³/β) up to an exponentially small term | version 2, `paper/p4-v2.pdf` | **on paper only, not in Lean** |

**This is not a proof of the Yang–Mills mass gap.** The limit is ultraweak and the boundary is free. The gap closes like 1/m and is a finite-size effect. Nothing is shown at logarithmic tuning or on periodic boxes.

## What is new and what is not

- The fixed-cube asymptotic is due to Bhattacharjee and collaborators (Theorem A10 in version 2 of their preprint, Theorem A9 in [version 4](https://doi.org/10.20944/preprints202611.1282.v4) and [version 5](https://doi.org/10.20944/preprints202611.1282.v5)).
- **Correction to version 1.** Version 1 gave priority for the joint limit to `open-box.md` and proposed the window β/m¹⁰ → ∞ as an improvement. Three earlier notes were missing. [KirtusJ's note](https://github.com/KirtusJ/Millennium-Prize-Problems/tree/9bdb93711fda9725295e25ad8da1dac7acc83afc/yang-mills/transfer-operator/weak-cavity) (pushed to GitHub on 23 November 2026) is the earliest we know. It has a joint limit with the six lowest singlet levels, under β/m³⁸ → ∞ in the isotropic SU(2) case. [J. Hennessy's note](https://github.com/JeremyHennessy/Quantum-index/blob/4a31aabd403f1039865e8319c9c95ec969cf4dc5/yang-mills/archive/continuation/2026-12-01-joint-open-3d-compact-width.md) (pushed to GitHub on 3 December 2026) has them for m ≤ β^η, η < 1/44. [E. Yeung's note](https://github.com/ernestyalumni/mathphysics/blob/17a2eada2365b14f4598f4b7d41272e01fe22413/docs/plans/yang-mills-mass-gap/notes/YM-R428c-opencube-gaussian.md) (committed 16 December, pushed to GitHub on 18 December 2026) has the error O(m⁴/√β) and the window β/m¹⁰ → ∞. The window of version 1 and the order of its error are therefore not new.
- `open-box.md` (nihilist-narwhal, 17 December 2026) requires β growing faster than m¹⁶ log³β. We read it on 22 December 2026. Its repository was no longer publicly accessible on 23 December 2026.
- We read the statements of these notes and did not verify their proofs. The push dates come from GitHub's activity log. All three were public before version 1 was released on 25 December 2026. None of them appears in the working files kept from version 1, and the author did not know the notes of Hennessy and Yeung at that time.
- [N. Abdul-Hadi](https://github.com/nazeeh111/open-physics/blob/13412facdc5057031edad31412351a1bd99e96ea/problems/yang-mills-existence-mass-gap/paper/fourth-window.tex) has the condition n⁴ log n = o(β) for a different quantity, the joint law of two plaquettes at distance n on periodic lattices.
- What is proposed here: the window β/m⁴ → ∞ (version 2), the Lean verification for β/m¹⁰ → ∞ and the value 3/64 for a bounded observable (version 1). We have not found these elsewhere, which is not a proof of novelty.
- No exponent is claimed to be optimal. The constants are not explicit.
- The general scheme of version 1 was used earlier for a different geometry in the [open Wilson tube study](https://rstation.ai/problems/yang_mills/papers/9).

## What is verified in Lean

Only version 1 of the paper. Nothing in version 2 beyond version 1 has a formal counterpart. The Lean files are unchanged from release 1.0.0.

| Paper, version 1 | Lean | File in `P4Uniform/` |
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

For version 2 (both need NumPy, recorded runs in `checks/p4-v2.txt`):

```sh
python3 checks/check_transverse.py 4   # m = 2, 3, 4, 6 were recorded
python3 checks/check_transport.py
```

The last digits of the NumPy outputs may vary. `fedelta.py` and `fedelta_wilson.py` compare the Lean definitions with the paper numerically.

## Use of generative AI and status

AI use in this work is substantial and affects every part of it. The proofs, the Lean code, the scripts and the text were produced with generative AI systems (Astra 6.3 and Claude Opus 5.6) under the author's direction. OpenAI Codex assisted with the reorganization of the proof, literature comparison, scripts and drafting. The Lean code was written by Claude. A separate Claude session compared the formal statements with the paper and recompiled the 47 modules.

For version 2, the argument for the window m⁴ was produced by Astra 6.3. Claude Opus 5.6 checked it and wrote the text, and a separate session of the same model re-read it once and searched for earlier work.

The author is an undergraduate physics student at the University of Turin and not a specialist in this field. The author managed the AI systems, directed them where possible, and checked the output of version 1 by comparing them with one another and rereading the steps. The checks for version 2 were the same cross-checks between the AI systems. The AI systems are not authors. The author takes responsibility for the content.

No expert has reviewed the manuscripts or the code, and there has been no peer review.

## Licenses

Software: [Apache-2.0](LICENSE). Manuscripts in `paper/`: [CC BY 4.0](paper/LICENSE). See [NOTICE](NOTICE).
