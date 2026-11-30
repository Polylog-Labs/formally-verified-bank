#!/bin/sh
set -eu
cd "$(dirname "$0")/.."
./scripts/compile.sh
lake build
lake env lean scripts/Audit.lean
