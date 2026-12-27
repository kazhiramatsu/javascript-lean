import ReplayBasis
import Test262DynamicDormant
import Test262ModuleSyntax

open JsProof.Test262
def echoGraph (files : List Modules.File) : IO Unit := do
  let data := files.toArray.map fun f => Lean.Json.arr #[.str f.name, .str f.source]
  IO.println ("source " ++ (Lean.Json.arr data).compress)
