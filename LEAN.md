# Verifying the RAR collapse proof

Extract this setup into the root of [stanczr-star/King](https://github.com/stanczr-star/King), beside `RAR_Collapse_Taylor.lean`. The archive contains only supporting files. It leaves the proof and the repository README in place.

## Run the check

Install [Lean through Elan](https://lean-lang.org/install/) and Git. Open a terminal in the repository root. On macOS or Linux run

```sh
sh verify-collapse.sh
```

The first run needs internet access to obtain the pinned compiler, packages and compiled Mathlib modules. The script selects the cache entries from the imports in the proof. It builds the project and checks the axiom reports for the 214 theorems listed in [Audit.lean](Audit.lean). The audit can take several minutes.

For a quick rebuild after editing the proof, run `lake build`. To inspect every axiom report, run `lake env lean Audit.lean`.

## Manual commands

The following commands also work from PowerShell. This route downloads the full Mathlib cache and prints all axiom reports.

```text
lake exe cache get
lake build
lake env lean Audit.lean
```

The pinned proof passed `lake build` with Lean 4.24.0 on Linux. All 214 axiom reports listed only `propext`, `Classical.choice` and `Quot.sound`. The main theorem returned the following report.

```text
'RAR.Taylor.metric_collapse' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The script compares each report with that three-axiom list and fails on a missing or unexpected report, including a dependency on `sorryAx`.

## Pinned versions

| Component | Version or revision |
| --- | --- |
| [Lean toolchain](lean-toolchain) | `leanprover/lean4:v4.24.0` |
| [Mathlib](https://github.com/leanprover-community/mathlib4/tree/f897ebcf72cd16f89ab4577d0c826cd14afaafc7) | `v4.24.0` at `f897ebcf72cd16f89ab4577d0c826cd14afaafc7` |
| [Proof used for this check](https://github.com/stanczr-star/King/blob/91d5b053c6ffa3683b79f3d6a01fab19ac43ca01/RAR_Collapse_Taylor.lean) | King commit `91d5b053c6ffa3683b79f3d6a01fab19ac43ca01` |

Keep the extensionless `lean-toolchain`, [lakefile.toml](lakefile.toml) and [lake-manifest.json](lake-manifest.json) together. The Lake target is `RAR_Collapse_Taylor`. The manifest locks the dependency revisions. Lake creates its local build directory under `.lake/`.

## Scope

`RAR.King.lemma_two` proves the RAR moment inequalities. `RAR.Taylor.metric_collapse` proves the trapping and delay conclusions under the stated local derivative bounds and limiting field identities. The analytical justification of those hypotheses for the Einstein–Euler and Einstein–Vlasov solutions remains in the paper.
