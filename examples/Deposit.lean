import Bank.Execution

open Bank

-- A single-user history can use this deliberately constant mapping key.
-- The example satisfies exactly the storage assumptions for observing Alice.
private def exampleHash : Word → Word → Word := fun _ _ => 17

example : LayoutOn exampleHash (fun u => u == 7) := by
  constructor
  · intro u v hu hv _
    simp only [beq_iff_eq] at hu hv
    exact hu.trans hv.symm
  · intro _ _
    simp [Apart, exampleHash]

/-- One worked example. The proofs quantify over arbitrary inputs. -/
def main (args : List String) : IO Unit := do
  let initialStore := put (fun _ => 0) 0 42
  let input : Inputs := ⟨7, 8, 0, 100000, 5, initialStore, exampleHash, 0, 0⟩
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
