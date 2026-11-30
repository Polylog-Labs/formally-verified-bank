# A formally verified ERC-20 bank

A small Solidity contract accepts deposits of one token and lets each depositor withdraw their balance. Lean 4 checks properties of the **creation and deployed EVM bytecode** produced by Solidity 0.8.24, using the Shanghai interpreter defined in this repository. The proof starts at program counter zero, follows the dispatcher, checks the outgoing token call, and accounts for every committed storage write.

The `calldata_refines_at` theorem covers every calldata byte string shorter than 2⁶⁴ bytes, including unknown selectors, short arguments and trailing bytes. It assumes the caller’s balance slot is separate from the token, total and guard slots. [Runtime theorem](formal/Bank/Interface.lean)

For any finite history of deposits, withdrawals and direct donations, `participants_safe` proves that the sum of the distinct callers’ final balances equals `totalDeposits` and that the modeled token reserves cover that total. The storage premise can be checked for just those callers. The result assumes sufficient gas and an exact-transfer token. Agreement between the local interpreter and an Ethereum client is a separate trust assumption. [History theorem](formal/Bank/Deployment.lean) · [Verification boundary](#verification-boundary)

## Run the proof

Install the Lean toolchain manager `elan` and the native `solc` 0.8.24 compiler. Lake selects Lean 4.29.1 from `lean-toolchain`. The Lean package has zero external dependencies. If your compiler lives outside `PATH`, set `SOLC` to its absolute path. [Lean installation](https://lean-lang.org/install/) · [Solidity 0.8.24 binaries](https://github.com/ethereum/solidity/releases/tag/v0.8.24)

```sh
./scripts/verify.sh
```

This recompiles the Solidity source, compares both images byte for byte with the Lean literals, builds the proofs, and audits their axiom dependencies. To study the checked-in bytecode with just Lean, run `lake build`. The compiler settings are Shanghai, via IR, optimizer enabled with 200 runs, and no CBOR metadata. [Compiler invocation](scripts/compile.sh)

## Follow one deposit

Start with an empty bank. Alice deposits five token units. The specification requires one zero-ETH `transferFrom(Alice, bank, 5)` call to the configured token. If the token accepts and both additions fit in 256 bits, Alice's balance and the total become five. Every other storage slot has its original value at transaction end. If the second addition overflows after the token has accepted, the entire transaction reverts, including the token movement. [Bank.sol](contracts/Bank.sol) · [Independent specification](formal/Bank/Spec.lean)

```sh
lake env lean --run examples/Deposit.lean
# Deposit 5 from an empty account. Bytecode balance 5, specification balance 5, total 5.
```

Try breaking the Solidity implementation.

```sh
./scripts/mutation.sh
```

The script changes the deposit credit to `+= 1` in a temporary copy and regenerates both bytecode images. For the same five-unit deposit, Lean's execution now gives a user balance of one and a total of five. The specification still requires five, and the deposit proof fails. The script checks both the concrete discrepancy and the proof rejection. [Mutation experiment](scripts/mutation.sh)

## Read the proofs

| Question | Where to look |
| --- | --- |
| What must a successful call do? | `specification` checks call value, lock, mathematical amount bounds and token acceptance. It gives the complete final storage function and the required external call. [Spec.lean](formal/Bank/Spec.lean) |
| How are bytes executed? | `decode` skips PUSH payloads and records instruction boundaries. `run` interprets the opcodes. Symbolic conditions explore both branches. Unsupported execution and exhausted proof fuel give a distinct `stuck` result. [Machine.lean](formal/Bank/Machine.lean) |
| How do opcode calculations become mathematical claims? | `eval_calc` checks constant folding and selector extraction. `eval_readStore` proves that symbolic reads observe the latest write, including possible address aliases. [Words.lean](formal/Bank/Words.lean) |
| Which bytes does the theorem cover? | `constructor_paths` and the runtime path equalities evaluate the literal images in the kernel. `all_paths` also checks dispatch with symbolic calldata length and contents. [Bytecode.lean](formal/Bank/Bytecode.lean) · [Paths.lean](formal/Bank/Paths.lean) · [Dispatch.lean](formal/Bank/Dispatch.lean) |
| Where is bytecode equated to the spec? | `bytecode_eq_spec_at` equates success or revert, final raw storage, outgoing committed calls, and successful return data for deposits and withdrawals. Its inputs include arbitrary raw storage, 160-bit callers, 256-bit amounts and token response functions. `runtime_eq_interface_at` lifts this to the full public interface, including getters and rejected calldata. [Refinement.lean](formal/Bank/Refinement.lean) · [Interface.lean](formal/Bank/Interface.lean) |
| How is external money connected to storage? | `settle` reads the target, selector, sender, recipient and amount of the actual outgoing call. `transaction_refines_on` proves that projecting the resulting world into a ledger gives exactly the abstract step. [History.lean](formal/Bank/History.lean) |
| Why do the properties hold for every history? | `sum_replace` accounts for changing one of the finite set of address balances. `commit_preserves` proves conservation and solvency for one transition. `history_safe_on` applies that result by induction. [Ledger.lean](formal/Bank/Ledger.lean) · [History.lean](formal/Bank/History.lean) |
| How does the argument start at deployment? | `deploys_bank` proves that canonical construction initializes fresh storage and returns the verified runtime image. `participants_safe` starts from that storage with any initial token prefunding. [Deployment.lean](formal/Bank/Deployment.lean) |

Withdrawal safety follows from the precondition `amount ≤ balances[caller]`. The committed update credits or debits the exact amount and preserves each other balance whose storage key is separate from the updated slots. Reverted calls restore the prior bank and token state. `step_round_trip` proves that a successful deposit followed by an accepted withdrawal of the same amount restores the bank ledger, including any original surplus. Wallet allowances and transaction fees are outside that ledger. [Ledger theorems](formal/Bank/Ledger.lean)

## Verification boundary

- **EVM semantics.** The repository contains a small, reviewable Shanghai instruction interpreter specialized to this program's operations. Its correspondence to Ethereum clients is a trust assumption. The proof uses sufficient gas and compares transaction outcomes and committed state. It abstracts gas costs, fees, revert payloads and token logs. The instruction budget of 300 is checked by the path certificates. An exhausted path would fail the certificate. [Interpreter](formal/Bank/Machine.lean) · [Ethereum execution specifications](https://github.com/ethereum/execution-specs)
- **Token semantics.** The configured address hosts an exact-transfer token returning an ABI boolean. The interpreter models a 32-byte true or false return word, or a revert with empty data. Wallet funds, allowance and token policy determine which permitted reply occurs. The reserve model credits or debits once on commit. Callbacks, transfer fees, rebasing, no-return tokens and confiscation are outside this model. Economic actions use callers distinct from the bank. [Token settlement](formal/Bank/History.lean) · [ERC-20](https://eips.ethereum.org/EIPS/eip-20)
- **Storage layout.** Slot 0 holds the token address, slot 2 the total, and slot 3 the guard. A user's balance occupies `keccak256(abi.encode(user, uint256(1)))`. For `participants_safe`, `LayoutOn` requires distinct keys among the addresses that invoke the bank in the history and separation from the three scalar slots. Repeated callers count once. The theorem leaves balances at nonparticipant addresses outside the sum. The separate `bank_always_safe` theorem sums over **all** 2¹⁶⁰ addresses and assumes global injectivity on those keys. Collision resistance alone does not establish that premise for Keccak-256. [Layout premise](formal/Bank/Spec.lean) · [Solidity mapping layout](https://docs.soliditylang.org/en/v0.8.24/internals/layout_in_storage.html)
- **Proof checking.** The generated image is identified by byte comparison on every verification run. The Lean kernel checks the path certificates and the mathematical proofs. The axiom audit permits Lean's standard `propext`, `Quot.sound` and `Classical.choice`. Changing the source, compiler or settings can require new path certificates even when observable behavior is preserved. [Axiom audit](scripts/Audit.lean)
