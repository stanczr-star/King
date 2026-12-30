# Trapping from rest for relativistic fermionic King data

Robert Stańczy and Dorota Bors

## Latest manuscript · GitHub v4

**[PDF, 28 pages](Trapping_Hong.pdf)** · [LaTeX](Trapping_Hong.tex) · [Numerical supplement](ESM_1.zip) · [Release](https://github.com/stanczr-star/King/releases/tag/trapping-hong-v4)

Section 8 (p. 12) adds a lemma and proof comparing the ingoing null rays in the kinetic solution with the exterior in [C. M. Hong’s Theorem 2](https://hexagonmath.org/2612.10650v1). The introduction (p. 2) links to the lemma. See reference [9] on p. 23.

The numbered results and equations are unchanged from v3. The new lemma is proved analytically and falls outside the [Lean audit](../Readme.md#what-lean-verifies). The numerical supplement is shared with v3.

### Build v4

From the `Trapping` directory, run `pdflatex Trapping_Hong.tex` three times to resolve the cross-references. The source includes the figures and bibliography.

### Reproduce the v4 and v3 calculations

To reproduce Section 14 and Appendix A, unpack [ESM_1.zip](ESM_1.zip) into a fresh directory and follow `README.txt` there. The archive includes four Python programs, pinned package versions and the reference outputs in `data/`. The fourth program, `additional_checks.py`, checks the moments, the two-scale example and the earliest-slice comparison in Table 3.

## Earlier manuscripts

**[GitHub v3](https://github.com/stanczr-star/King/releases/tag/trapping-arma-v3)** · [PDF, 27 pages](Trapping_ARMA.pdf) · [LaTeX](Trapping_ARMA.tex) · [Original reproduction guide](https://github.com/stanczr-star/King/blob/trapping-arma-v3/Trapping/README.md)

The version prepared for *Archive for Rational Mechanics and Analysis* adds a stronger bound in Lemma 2 and a detailed proof of uniform local existence in Section 5. To build this version, run `pdflatex Trapping_ARMA.tex` three times.

[GitHub v2](https://github.com/stanczr-star/King/releases/tag/trapping-v2) · [v2 PDF](Trapping_v2.pdf) · [v2 LaTeX](Trapping_v2.tex) · [v1 PDF](archive/Trapping_v1.pdf) · [arXiv record](https://arxiv.org/abs/2612.20737) · [Version history](https://github.com/stanczr-star/King/commits/main/)

### Reproducing v2

Run pdfLaTeX twice on Trapping_v2.tex with TeX Live 2025. All graphics and references are in the source. No shell escape is needed. The arXiv build produced 23 pages.

The scripts below were run with Python 3.12.16, NumPy 2.3.5 and SciPy 1.17.0. From this directory use

```sh
python3 rar_evolution.py --constraints
python3 rar_evolution.py --fine --constraints
python3 rar_evolution.py --fine --trace
python3 crossing_check.py --refine
python3 moment_check.py
```

| Program | Output included | Purpose |
| --- | --- | --- |
| rar_evolution.py | baseline.txt, refined.txt, both residual logs, trace.csv | Observer clock, constraints and Figure 1 |
| crossing_check.py | crossing_results.txt | Marginal radii, affine time, equal-radius speed on two grids |
| moment_check.py | moment_results.txt | Three-moment reconstruction checked in two integration variables |

These are local quadrature and evolution tests. They do not prove the asymptotics, simulate null infinity or measure a final mass. Last digits depend on the platform.

## What was preserved

The archive contains the original [arXiv v1 PDF](https://arxiv.org/pdf/2612.20737v1) from 13 December 2026 under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) and a snapshot of the original project README. Relative links inside the snapshot refer to the [repository at 3af48f4](https://github.com/stanczr-star/King/tree/3af48f42a7788107f62cd7c196e4c982f278890a). The revised paper of 29 December 2026 expands that work. The [original Lean module](../RAR_Collapse_Taylor.lean) and workflow are preserved. The [extended module](../TrappingV2.lean) adds formal arguments for the revised results. The [proof map](../Verification.md) distinguishes the hypotheses in each statement from what Lean derives, and the [audit](../Audit.lean) covers both modules.

The paper describes the authors' use of ChatGPT in the analysis, code and writing. The standalone programs in this directory accompany v2.
