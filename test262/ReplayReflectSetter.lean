import ReplayBasis
import Test262SearchTrace
import Test262ReflectSetter

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "reflectSetterSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok source := SearchEffects.prepare body | throwError "invalid update"
  let .ok masked := Lex.prepare source | throwError "invalid token"
  let some stripped := Assignments.stripComments masked.1 | throwError "invalid comment"
  let some rewritten := Arrow.prepare stripped | throwError "invalid assignment"
  let .ok plain := Source.lexAll rewritten | throwError "unsupported token"
  let .ok ts := Lex.restore masked.2 plain | throwError "invalid restoration"
  let some program := ReflectSetter.parse ts | throwError "unsupported Reflect setter script"
  let trace : SearchTrace ReflectSetter.Code :=
    ⟨source,masked,stripped,rewritten,plain,ts,program⟩
  return Lean.ShareCommon.shareCommon (Lean.toExpr trace)
