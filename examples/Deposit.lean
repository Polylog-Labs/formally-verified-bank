import Bank.Execution

open Bank

/-- One worked example. The proofs quantify over arbitrary inputs. -/
def main (args : List String) : IO Unit := do
  let initialStore := put (fun _ => 0) 0 42
  -- For this example a single mapping entry at key 17 is enough.
  let input : Inputs := ⟨7, 8, 0, 100000, 5, initialStore, (fun _ _ => 17), 0, 0⟩
  let accepts : Call → Reply := fun _ => .yes
  let .ok got calls _ _ := runMethod .deposit input accepts
    | throw (IO.userError "bytecode did not commit")
  let .ok want _ _ _ := specification .deposit input accepts
    | throw (IO.userError "specification did not commit")
  let balance := (got 17).toNat
  let expected := (want 17).toNat
  IO.println s!"Deposit 5 from an empty account. Bytecode balance {balance}, specification balance {expected}, total {(got 2).toNat}."
  unless calls = [request .deposit input] && got 2 = 5 && expected = 5 do
    throw (IO.userError "unexpected transaction or token call")
  let wantedBalance := if args == ["--mutated"] then 1 else 5
  unless balance = wantedBalance do throw (IO.userError "unexpected bytecode balance")
