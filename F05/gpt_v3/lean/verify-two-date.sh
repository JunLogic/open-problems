#!/usr/bin/env bash
set -euo pipefail

source_dir="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd -P)"
project_dir="$source_dir/../../claude/lean_mathlib"
if (( $# > 1 )); then
  printf 'Usage: %s [scratch directory outside synced Documents]\n' "$0" >&2
  exit 2
fi
if (( $# == 1 )); then
  scratch="$1"
else
  scratch="$(mktemp -d "${TMPDIR:-/tmp}/f05-two-date.XXXXXX")"
fi
mkdir -p "$scratch/F05"
printf 'Lean scratch project: %s\n' "$scratch" >&2
cp "$project_dir"/{lakefile.toml,lake-manifest.json,lean-toolchain} "$scratch/"
cp "$project_dir"/F05/{Imports,RepairDefs,RepairChain,RepairStep}.lean "$scratch/F05/"
cp "$source_dir"/{TwoDateBinary,TwoDateBound}.lean "$scratch/F05/"
cd "$scratch"

lake exe cache get Mathlib.Tactic.Linarith Mathlib.Tactic.FieldSimp \
  Mathlib.Tactic.LinearCombination Mathlib.Tactic.Positivity Mathlib.Data.Real.Basic \
  Mathlib.Algebra.Order.BigOperators.Group.Finset Mathlib.Tactic.Ring \
  Mathlib.Algebra.BigOperators.Ring.Finset Mathlib.Tactic.SplitIfs Mathlib.Tactic.NormNum \
  Mathlib.Algebra.BigOperators.Field Mathlib.Topology.Order.Compact \
  Mathlib.Topology.Instances.Real.Lemmas Mathlib.Tactic.FinCases \
  Mathlib.Algebra.BigOperators.Fin >&2

printf '$ lean --version\n'
lean --version
printf '\n$ git -C .lake/packages/mathlib describe --tags --exact-match\n'
git -C .lake/packages/mathlib describe --tags --exact-match
printf '\n$ git -C .lake/packages/mathlib rev-parse HEAD\n'
git -C .lake/packages/mathlib rev-parse HEAD
printf '\n$ lake build F05.TwoDateBinary F05.TwoDateBound\n'
lake build F05.TwoDateBinary F05.TwoDateBound
