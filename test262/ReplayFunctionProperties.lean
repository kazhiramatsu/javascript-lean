import ReplayBasis
import Test262SineAccuracy
import Test262SineClosure
import Test262CallbackOrder
import Test262CallParameter
import Test262OrdinaryDynamic
import Test262CallWith
import Test262FunctionCompute
import Test262CallArguments
import Test262FunctionAliasChunk
import Test262FunctionResolution
import Test262FunctionAlias
import Test262FunctionReturn
import Test262FunctionNew
import Test262FunctionAccess
import FlowFunctionNewFile
import FlowFunctionReturnFile
import FlowFunctionAliasFile
import FlowFunctionResolutionFile
import FlowFunctionComputeFile
import FlowCallArgumentsFile
import FlowCallWithFile
import FlowOrdinaryDynamicFile
import FlowCallParameterFile
import FlowCallbackOrderFile
import FlowSineClosureFile
import FlowFunctionAccessFile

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


structure AliasChunks where
  c0 : FunctionAlias.Chunk.Piece
  c1 : FunctionAlias.Chunk.Piece
  c2 : FunctionAlias.Chunk.Piece
  c3 : FunctionAlias.Chunk.Piece
  c4 : FunctionAlias.Chunk.Piece
  c5 : FunctionAlias.Chunk.Piece
  c6 : FunctionAlias.Chunk.Piece
  c7 : FunctionAlias.Chunk.Piece
  program : FunctionAlias.Program
  deriving Lean.ToExpr

elab "ordinaryAlias%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := FunctionAlias.lex body | throwError "unsupported FunctionAlias Script token"
  let some p := FunctionAlias.read .both ts | throwError "invalid FunctionAlias Script test syntax"
  let mut chars := JsProof.bytes body
  let divide := chars.length > 1800 && (match p with | .chain _ => true | _ => false)
  let mut line := false
  let mut pieces : Array FunctionAlias.Chunk.Piece := #[]
  for i in [:8] do
    let start := chars
    let initial := line
    let len := start.length
    let target := len - len / (8-i)
    let mut ticks := 0
    let terminal := i == 7
    if divide || terminal then
      while !chars.isEmpty && (terminal || chars.length > target || chars.head? != some '\n') do
        let c :: cs := chars | throwError "unexpected Alias checkpoint"
        let some (q,tail) := FunctionAlias.piece line c cs | throwError "unsupported Alias lexeme"
        chars := tail
        line := q.after
        ticks := ticks + 1
    let boundary := !terminal && chars.head? == some '\n' && divide
    if !boundary && !terminal then
      chars := start
      line := initial
      ticks := 0
    let some (tokens,_,_) := FunctionAlias.Chunk.block ticks initial start
      | throwError "invalid Alias block"
    let raw := (start.take (len - chars.length)).map (fun c => c.toNat.toUInt8)
    let some text := String.fromUTF8? raw.toByteArray | throwError "invalid Alias UTF-8 boundary"
    pieces := pieces.push ⟨text,ticks,line,tokens,boundary⟩
    if boundary then
      chars := chars.tail
      line := true
  let [c0,c1,c2,c3,c4,c5,c6,c7] := pieces.toList | throwError "incomplete Alias partition"
  return Lean.toExpr (AliasChunks.mk c0 c1 c2 c3 c4 c5 c6 c7 p)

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

elab "ordinaryArgumentsSloppy%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := CallArguments.lex body | throwError "unsupported CallArguments Script token"
  let some p := CallArguments.read .sloppy ts | throwError "invalid CallArguments Script test syntax"
  return Lean.toExpr (ts,p)


elab "ordinaryArguments%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := CallArguments.lex body | throwError "unsupported CallArguments Script token"
  let some p := CallArguments.read .both ts | throwError "invalid CallArguments Script test syntax"
  return Lean.toExpr (ts,p)

elab "ordinaryCompute%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := FunctionCompute.lex body | throwError "unsupported FunctionCompute token"
  let some p := FunctionCompute.parse ts | throwError "invalid FunctionCompute test syntax"
  return Lean.toExpr (ts,p)

elab "ordinaryWithSloppy%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := CallWith.lex body | throwError "unsupported CallWith token"
  let some p := CallWith.parse ts | throwError "invalid CallWith test syntax"
  return Lean.toExpr (ts,p)

elab "ordinaryDynamicSloppy%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := OrdinaryDynamic.lex body | throwError "unsupported dynamic function token"
  let some p := OrdinaryDynamic.read .sloppy ts | throwError "invalid dynamic function test syntax"
  return Lean.toExpr (ts,p)


elab "ordinaryDynamic%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := OrdinaryDynamic.lex body | throwError "unsupported dynamic function token"
  let some p := OrdinaryDynamic.read .both ts | throwError "invalid dynamic function test syntax"
  return Lean.toExpr (ts,p)

elab "ordinaryDynamicStrict%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := OrdinaryDynamic.lex body | throwError "unsupported dynamic function token"
  let some p := OrdinaryDynamic.read .strict ts | throwError "invalid dynamic function test syntax"
  return Lean.toExpr (ts,p)

elab "ordinaryParameterSloppy%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := CallParameter.lex body | throwError "unsupported CallParameter token"
  let some p := CallParameter.parse ts | throwError "invalid CallParameter test syntax"
  return Lean.toExpr (ts,p)

elab "ordinaryComparator%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := CallbackOrder.lex body | throwError "unsupported CallbackOrder token"
  let some p := CallbackOrder.parse ts | throwError "invalid CallbackOrder test syntax"
  return Lean.toExpr (ts,p)

elab "ordinarySine%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := SineClosure.lex body | throwError "unsupported SineClosure token"
  let some p := SineClosure.parse ts | throwError "invalid SineClosure test syntax"
  return Lean.toExpr (ts,p)

elab "sineAccuracy%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := SineAccuracy.lex body | throwError "unsupported threshold token"
  unless SineAccuracy.matchesScript ts do throwError "invalid derivative threshold syntax"
  return Lean.toExpr ts
