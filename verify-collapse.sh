#!/bin/sh
# Run with "sh verify-collapse.sh" from a checkout of King.
set -eu
cd "$(dirname "$0")"
if [ ! -f RAR_Collapse_Taylor.lean ]; then
    echo "Place the setup files next to RAR_Collapse_Taylor.lean." >&2
    exit 1
fi

# Load just the cache entries needed by the proof and their dependencies.
set -f
set -- $(awk '/^import Mathlib\./ {print $2}' RAR_Collapse_Taylor.lean)
if [ "$#" -eq 0 ]; then
    echo "No Mathlib imports found in RAR_Collapse_Taylor.lean." >&2
    exit 1
fi
lake env lean --version
lake exe cache get "$@"
lake build

# Check every theorem named in Audit.lean, including the main theorem.
echo "Checking theorem dependencies. This may take a few minutes."
report=$(mktemp "${TMPDIR:-/tmp}/rar-audit.XXXXXXXX")
trap 'rm -f "$report"' EXIT
if ! lake env lean Audit.lean > "$report" 2>&1; then
    cat "$report" >&2
    exit 1
fi
awk '
    NR == FNR {
        if ($1 == "#print" && $2 == "axioms") requested[$3] = 1
        next
    }
    / depends on axioms: / {
        name = substr($1, 2, length($1) - 2)
        if (!(name in requested)) next
        if ($0 !~ / depends on axioms: \[propext, Classical[.]choice, Quot[.]sound\]$/) {
            print "Unexpected axiom report for " name
            print $0
            failed = 1
        }
        seen[name] = 1
        if (name == "RAR.Taylor.metric_collapse") print $0
    }
    END {
        for (t in requested) {
            if (!(t in seen)) {print "Missing result for " t; failed = 1}
            n++
        }
        if (failed || !("RAR.Taylor.metric_collapse" in seen)) exit 1
        print "Axiom check passed for " n " theorems."
    }
' Audit.lean "$report"
