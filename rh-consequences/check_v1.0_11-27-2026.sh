#!/bin/sh
# Kernel-check both files inside a built clone of leanprover-community/riemann-hypothesis
# (tested at commit 8c828ed, Lean v4.37.0-rc1). Usage: ./check_v1.0_11-27-2026.sh /path/to/riemann-hypothesis
set -e
RH="${1:?path to a built riemann-hypothesis clone}"
HERE="$(cd "$(dirname "$0")" && pwd)"
cd "$RH"
lake env lean "$HERE/WallsMeetRH_v1.0_11-27-2026.lean"
lake env lean "$HERE/WallsMeetRHSharp_v1.0_11-27-2026.lean"
lake env lean "$HERE/WallsMeetRHVonKoch_v1.0_11-27-2026.lean"
# The wing-family file imports the Sharp file as a module: see check-wings_v1.0_11-27-2026.sh "$RH"
