import Away
import Above

/-!
Report declarations directly mentioning Lean's placeholder axiom reachable
from the chosen roots. Diagnostic only. The specification remains unproved here.
Willy Nilsson, with substantial AI assistance. Research draft. No priority claim.
-/

open Lean
namespace DoubleCover.TraceInputs

private partial def walk (x : Name) (seen : NameSet) :
    Elab.Command.CommandElabM NameSet := do
  if seen.contains x then return seen
  let mut seen := seen.insert x
  if !(← collectAxioms x).contains ``sorryAx then return seen
  let some decl := (← getEnv).find? x | throwError "Cannot inspect {x}"
  let deps := decl.getUsedConstantsAsSet
  if deps.contains ``sorryAx then
    logInfo m!"  {x}"
    if (`DoubleCover).isPrefixOf x then throwError "Local placeholder in {x}"
  for dep in deps.toArray.qsort Name.lt do
    if dep != ``sorryAx then seen ← walk dep seen
  return seen

set_option maxHeartbeats 6000000 in
run_cmd do
  let mut seen : NameSet := {}
  for x in [``DoubleCover.away, ``DoubleCover.above] do
    logInfo m!"Additional direct placeholder dependencies for {x}"
    seen ← walk x seen

end DoubleCover.TraceInputs
