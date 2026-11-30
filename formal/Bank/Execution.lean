import Bank.Bytecode
import Bank.Spec

namespace Bank

def Message.interpret (i : Inputs) (m : Message) : Call :=
  ⟨(m.target.eval i).truncate 160, m.value.eval i, m.size, m.selector.eval i, m.args.map (W.eval i)⟩

def Tree.interpret (i : Inputs) (token : Call → Reply) : Tree → Outcome
  | .ok writes calls size out => .ok (applyWrites i writes) (calls.map (Message.interpret i)) size (out.map (W.eval i))
  | .revert => .revert
  | .stuck => .stuck
  | .branch w zero nonzero => if w.eval i = 0 then zero.interpret i token else nonzero.interpret i token
  | .call m yes no reverted => match token (m.interpret i) with
    | .yes => yes.interpret i token
    | .no => no.interpret i token
    | .reverted => reverted.interpret i token

def runMethod (k : Method) (i : Inputs) (token : Call → Reply) : Outcome :=
  (execute runtime (abi runtime k.selector true)).interpret i token

end Bank
