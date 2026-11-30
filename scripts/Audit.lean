import Bank
import Lean.Util.CollectAxioms
import Lean.Elab.Command

open Lean Elab Command in
run_cmd do
  let allowed := [`propext, `Quot.sound, `Classical.choice]
  -- Check everything declared by the project, including the computed path certificates.
  let env ← getEnv
  let mut count := 0
  for (name, info) in env.constants.toList do
    if `Bank |>.isPrefixOf name then
      if info.isUnsafe then throwError "unsafe declaration: {name}"
      if let .axiomInfo _ := info then throwError "project axiom: {name}"
      if let .thmInfo _ := info then
        for ax in ← collectAxioms name do
          unless allowed.contains ax do throwError "{name} depends on unexpected axiom {ax}"
        count := count+1
  unless count > 0 do throwError "no bank theorems found"
  logInfo m!"Checked axiom dependencies of {count} theorem declarations."
