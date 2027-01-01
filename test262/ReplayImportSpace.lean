import ReplayBasis
import Test262ModuleImportSpaceReplay
import FlowModuleSpaceFile

set_option backward.match.sparseCases false
set_option maxRecDepth 32000
open JsProof.Test262

-- The elaborator proposes only the tokens. A separate closed equality
-- on the original caller checks this proposal before either execution.
elab "importSpaceTokens%" filename:str asModule:str : term => do
  let body ← IO.FS.readFile filename.getString
  let g : ModuleImportSpace.Goal := if asModule.getString == "module" then .module else .script false
  let some ts := ModuleImportSpace.Scan.tokenize g body | throwError "unsupported namespace source"
  return Lean.toExpr ts

def echoGraph (files : List Modules.File) : IO Unit := do
  let data := files.toArray.map fun f => Lean.Json.arr #[.str f.name, .str f.source]
  IO.println ("source " ++ (Lean.Json.arr data).compress)
