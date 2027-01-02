#!/usr/bin/env bash
# Copyright (C) Dave Goel 2026--now. See LICENSE.
set -euo pipefail
cd "$(dirname "$0")/.."
sha256sum -c FROZEN_STATEMENTS_SHA256SUMS
if grep -rnE '\b(sorry|admit|native_decide|unsafe|implemented_by|extern|csimp|axiom|debug\.skipKernelTC)\b' \
  PlanetaryInduction.lean PlanetaryInduction RegistrySolution.lean
then
  echo 'Unexpected construct in the solution.' >&2
  exit 1
else
  status=$?
  if ((status != 1)); then exit "$status"; fi
fi
test "$(grep -c '^  sorry$' RegistryChallenge.lean)" = 38
test "$(grep -ow 'sorry' RegistryChallenge.lean | wc -l)" = 38
lake env lean --version
lake build PlanetaryInduction RegistryChallenge RegistrySolution
lake env lean PrintAxioms.lean
echo "ALL_CHECKS_PASSED"
