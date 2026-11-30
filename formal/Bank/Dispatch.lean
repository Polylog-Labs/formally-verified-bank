import Bank.Refinement

/-! The top-level dispatcher certificate uses symbolic calldata length, selector
and argument. Unknown selectors and every short-input path are included. -/
namespace Bank
namespace Dispatch

def select (n : W) (matched rest : Tree) : Tree :=
  .branch (.bin .eq n (.bin .shr 224 .firstWord)) rest matched

def sized (argumentBytes : W) : Tree → Tree
  | .branch .value body .revert =>
    .branch .value (.branch (.bin .slt (.bin .add (.num (-4)) .dataLength) argumentBytes) body .revert) .revert
  | _ => .stuck

def balance : Tree :=
  let addr := W.bin .band .arg Paths.mask
  .branch .value (.branch (.bin .sub .arg addr) (.ok [] [] 32 [.load (.hash addr 1)]) .revert) .revert

def dispatcher :=
  Tree.branch (.bin .eq (.bin .lt .dataLength 4) 0) .revert <|
    select 0x27e235e3 (sized 32 balance) <|
    select 0x2e1a7d4d (sized 32 Paths.withdraw) <|
    select 0x7d882097 (sized 0 (Paths.getter (.load 2))) <|
    select 0xb6b55f25 (sized 32 Paths.deposit) <|
    select 0xfc0c546a (sized 0 (Paths.getter (.bin .band (.load 0) Paths.mask))) .revert

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem all_paths : execute runtime (rawABI runtime) = dispatcher := by decide +kernel

end Dispatch
end Bank
