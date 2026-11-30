#!/bin/sh
set -eu
cd "$(dirname "$0")/.."
tmp=$(mktemp -d)
trap 'rm -r "$tmp"' EXIT
mkdir -p "$tmp/contracts" "$tmp/scripts"
cp -R formal examples lakefile.toml lake-manifest.json lean-toolchain "$tmp/"
cp scripts/compile.sh "$tmp/scripts/"
# Mutate only the temporary copy, then recompile both images.
sed 's/balances\[msg.sender\] += amount;/balances[msg.sender] += 1;/' \
    contracts/Bank.sol > "$tmp/contracts/Bank.sol"
if cmp -s contracts/Bank.sol "$tmp/contracts/Bank.sol"; then
    echo "Mutation did not match the source" >&2
    exit 1
fi
cd "$tmp"
./scripts/compile.sh --write
lake build Bank.Execution
lake env lean --run examples/Deposit.lean --mutated
if lake build Bank.Paths > proof.log 2>&1; then
    echo "Mutated deposit unexpectedly passed verification" >&2
    exit 1
fi
if ! grep -Fq '= deposit' proof.log; then
    cat proof.log >&2
    exit 1
fi
echo "Lean rejected the mutated deposit path certificate."
