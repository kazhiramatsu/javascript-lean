import ReplayBasis
import Test262ArraySearch
import Test262SearchEffects
import Test262Descriptor

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

deriving instance Lean.ToExpr for JsProof.Test262.Lex.Slot

-- Each proposed intermediate string and token stream has its own
-- kernel equality, including comment erasure and arrow rewriting.
structure SearchTrace (α : Type) where
  normalized : String
  masked : String × List Lex.Slot
  stripped : String
  rewritten : String
  plain : JsProof.Values.Source.Tokens
  tokens : Lex.Tokens
  statements : List α
  deriving Lean.ToExpr

def proposeSearch {α : Type} (source : String) (parse : Lex.Tokens → Option (List α)) :
    Option (SearchTrace α) := do
  let .ok masked := Lex.prepare source | none
  let stripped ← Assignments.stripComments masked.1
  let rewritten ← Arrow.prepare stripped
  let .ok raw := Assignments.lexAll masked.1 | none
  let .ok ts := Lex.restore masked.2 raw | none
  let ss ← parse ts
  return ⟨source, masked, stripped, rewritten, raw, ts, ss⟩

elab "searchSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let some trace := proposeSearch body SearchScripts.parse | throwError "unsupported array search"
  return Lean.toExpr trace

elab "searchEffectsSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok source := SearchEffects.prepare body | throwError "invalid update or comment"
  let some trace := proposeSearch source SearchEffects.parse | throwError "unsupported search effects"
  return Lean.toExpr trace

elab "descriptorSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let some trace := proposeSearch body DescriptorScripts.parse | throwError "unsupported descriptor script"
  return Lean.toExpr trace
