import ReplayBasis
import Test262LiveCertificate
import FlowModuleLiveFile

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

deriving instance Lean.ToExpr for Modules.Format
deriving instance Lean.ToExpr for Modules.Request
deriving instance Lean.ToExpr for Modules.ImportKind
deriving instance Lean.ToExpr for ModuleLive.Body
deriving instance Lean.ToExpr for ModuleLive.Callable
deriving instance Lean.ToExpr for ModuleLive.Call
deriving instance Lean.ToExpr for ModuleLive.Expr
deriving instance Lean.ToExpr for ModuleLive.Operation
deriving instance Lean.ToExpr for ModuleLive.Declaration
deriving instance Lean.ToExpr for ModuleLive.Cmd
deriving instance Lean.ToExpr for ModuleLive.UnitSource

elab "liveUnit%" name:str src:str : term => do
  let f := Modules.File.mk (← IO.FS.readFile name.getString) (← IO.FS.readFile src.getString)
  let some u := ModuleLive.Parse.one f | throwError "unsupported module input"
  return Lean.toExpr u

def echoGraph (files : List Modules.File) : IO Unit := do
  let data := files.toArray.map fun f => Lean.Json.arr #[.str f.name, .str f.source]
  IO.println ("source " ++ (Lean.Json.arr data).compress)
