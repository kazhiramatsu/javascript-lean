import ReplayBasis
import JModelModuleComponent
import Test262ModuleComponent

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

-- This elaborator proposes a tree. The kernel checks each tree against
-- the corresponding source before the component proof can use it.
elab "componentTree%" role:str filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let some ts := Modules.tokenizeModule body | throwError "unsupported module tokens"
  let tree := match role.getString with
    | "root" => (ModuleComponent.Read.root ts).map Lean.toExpr
    | "starter" => (ModuleComponent.Read.starter ts).map Lean.toExpr
    | "append" => (ModuleComponent.Read.append ts).map Lean.toExpr
    | "join" => (ModuleComponent.Read.join ts).map Lean.toExpr
    | "middle" => (ModuleComponent.Read.middle ts).map Lean.toExpr
    | "release" => (ModuleComponent.Read.release ts).map Lean.toExpr
    | _ => none
  let some result := tree | throwError "unsupported module syntax"
  return Lean.ShareCommon.shareCommon result

def echoGraph (files : List Modules.File) : IO Unit := do
  let data := files.toArray.map fun f => Lean.Json.arr #[.str f.name, .str f.source]
  IO.println ("source " ++ (Lean.Json.arr data).compress)
