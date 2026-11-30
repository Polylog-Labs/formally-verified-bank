import Bank
import Lean.Util.CollectAxioms
import Lean.Elab.Command

open Lean Elab Command in
run_cmd do
  let allowed := [`propext, `Quot.sound, `Classical.choice]
  -- Select by defining module so private and out-of-namespace declarations are included.
  let env ← getEnv
  let mut count := 0
  for (name, info) in env.constants.toList do
    let some idx := env.getModuleIdxFor? name | continue
    if `Bank |>.isPrefixOf env.header.moduleNames[idx.toNat]! then
      if info.isUnsafe then throwError "unsafe declaration: {name}"
      if let .axiomInfo _ := info then throwError "project axiom: {name}"
      if let .thmInfo _ := info then
        for ax in ← collectAxioms name do
          unless allowed.contains ax do throwError "{name} depends on unexpected axiom {ax}"
        count := count+1
  unless count > 0 do throwError "no bank theorems found"
  logInfo m!"Checked axiom dependencies of {count} theorem declarations."
