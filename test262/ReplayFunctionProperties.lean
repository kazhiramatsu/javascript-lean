import ReplayBasis
import Test262FunctionResolution
import Test262FunctionAlias
import Test262FunctionReturn
import Test262FunctionNew
import Test262FunctionAccess

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "functionAccessSloppy%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := FunctionAccess.lex body | throwError "unsupported function property token"
  let some p := FunctionAccess.read .sloppy ts | throwError "invalid function property test syntax"
  return Lean.toExpr (ts,p)


elab "functionAccess%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := FunctionAccess.lex body | throwError "unsupported function property token"
  let some p := FunctionAccess.read .both ts | throwError "invalid function property test syntax"
  return Lean.toExpr (ts,p)

elab "functionAccessStrict%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := FunctionAccess.lex body | throwError "unsupported function property token"
  let some p := FunctionAccess.read .strict ts | throwError "invalid function property test syntax"
  return Lean.toExpr (ts,p)

elab "ordinaryNew%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := FunctionNew.lex body | throwError "unsupported ordinary constructor token"
  let some p := FunctionNew.read .plain ts | throwError "invalid ordinary constructor test syntax"
  return Lean.toExpr (ts,p)


elab "ordinaryNewProperty%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := FunctionNew.lex body | throwError "unsupported ordinary constructor token"
  let some p := FunctionNew.read .properties ts | throwError "invalid ordinary constructor test syntax"
  return Lean.toExpr (ts,p)

elab "ordinaryReturnSloppy%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := FunctionReturn.lex body | throwError "unsupported ordinary function result token"
  let some p := FunctionReturn.read .sloppy ts | throwError "invalid ordinary function result test syntax"
  return Lean.toExpr (ts,p)


elab "ordinaryReturn%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := FunctionReturn.lex body | throwError "unsupported ordinary function result token"
  let some p := FunctionReturn.read .both ts | throwError "invalid ordinary function result test syntax"
  return Lean.toExpr (ts,p)

elab "ordinaryAliasSloppy%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := FunctionAlias.lex body | throwError "unsupported FunctionAlias Script token"
  let some p := FunctionAlias.read .sloppy ts | throwError "invalid FunctionAlias Script test syntax"
  return Lean.toExpr (ts,p)


elab "ordinaryAlias%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := FunctionAlias.lex body | throwError "unsupported FunctionAlias Script token"
  let some p := FunctionAlias.read .both ts | throwError "invalid FunctionAlias Script test syntax"
  return Lean.toExpr (ts,p)

elab "ordinaryResolutionSloppy%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := FunctionResolution.lex body | throwError "unsupported FunctionResolution Script token"
  let some p := FunctionResolution.read .sloppy ts | throwError "invalid FunctionResolution Script test syntax"
  return Lean.toExpr (ts,p)


elab "ordinaryResolution%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := FunctionResolution.lex body | throwError "unsupported FunctionResolution Script token"
  let some p := FunctionResolution.read .both ts | throwError "invalid FunctionResolution Script test syntax"
  return Lean.toExpr (ts,p)
