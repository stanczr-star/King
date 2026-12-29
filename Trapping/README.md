# Trapping from rest for relativistic fermionic King data

Robert Stańczy and Dorota Bors

[Revised manuscript](Trapping_v2.pdf) · [Source](Trapping_v2.tex) · [arXiv record](https://arxiv.org/abs/2612.20737) · [Original paper](archive/Trapping_v1.pdf) · [Version history](https://github.com/stanczr-star/King/commits/main/)

## Reproduction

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

The paper describes the authors' use of ChatGPT in the analysis, code and writing. The computations in this directory include the revised tests.
