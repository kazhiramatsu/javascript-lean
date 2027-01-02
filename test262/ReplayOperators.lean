import ReplayBasis
import JModelPowerTableFile
import Test262LongLiteral
import Test262OperatorTables
import Test262Binary
import Test262BinaryFrame
import Test262BinarySequence
import FlowBinaryFile

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
open JsProof.Test262 JsProof.Values

elab "binaryScriptSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := BinaryScript.lexAll body | throwError "unsupported operator token"
  let some p := BinaryScript.parse false ts | throwError "unsupported operator syntax"
  return Lean.toExpr (ts,p)

open JsProof.Test262.BinaryScript
open JsProof.Test262.BinaryScript.Block

private def operatorTicks : Nat → Bool → List Char → Option (Nat × Bool)
  | 0,_,_ => none
  | _+1,line,[] => some (0,line)
  | k+1,line,c::cs => do
    let (part,rest) ← BinaryScript.Lex.read line c cs
    let (n,out) ← operatorTicks k part.after rest
    return (n+1,out)

private def operatorCount : Nat → BinaryScript.Tokens → Option Nat
  | 0,_ => none
  | _+1,[] => some 0
  | k+1,t::ts => do
    let (_,rest) ← BinaryScript.Read.one false (t::ts)
    return (← operatorCount k rest) + 1

private def operatorPiece (text : String) (line : Bool) : Option Block.Frame := do
  let cs := JsProof.bytes text
  let (ticks,after) ← operatorTicks (text.utf8ByteSize+1) line cs
  let some (ts,_,[]) := Block.scan ticks line cs | none
  let some first := ts.head? | none
  return ⟨text,ticks,← operatorCount (ts.length+1) ts,first,after⟩

elab "binaryBlockSnapshot%" filename:str : term => do
  let text ← IO.FS.readFile filename.getString
  -- An invalid boundary or line bit can only invalidate the proposal.
  let some frame := operatorPiece text false | throwError "unsupported operator group"
  return Lean.toExpr frame

elab "binarySequenceSnapshot%" filename:str : term => do
  let text ← IO.FS.readFile filename.getString
  let some frame := operatorPiece text false | throwError "unsupported operator segment"
  let .ok ts := BinaryScript.lexAll text | throwError "unsupported operator tokens"
  let some p := BinaryScript.parse false ts | throwError "unsupported operator program"
  return Lean.toExpr (BinaryScript.Sequence.Part.mk frame p)

elab "operatorTablesSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let .ok ts := OperatorTable.lexAll body | throwError "unsupported numeric table token"
  let some p := OperatorTable.parse ts | throwError "unsupported numeric table loop"
  return Lean.toExpr (ts,p)

private def literalPart (text : String) : Option BinaryScript.LongLiteral.Prefix := do
  let cs := JsProof.bytes text
  let (ticks,after) ← operatorTicks (text.utf8ByteSize+1) false cs
  let some (ts,_,[]) := Block.scan ticks false cs | none
  return ⟨text,ticks,ts,after⟩

elab "longLiteralSnapshot%" filename:str : term => do
  let some a := literalPart (← IO.FS.readFile (filename.getString ++ ".front"))
    | throwError "unsupported first string prefix"
  let some b := literalPart (← IO.FS.readFile (filename.getString ++ ".middle"))
    | throwError "unsupported second string prefix"
  let .ok ts := BinaryScript.lexAll (← IO.FS.readFile (filename.getString ++ ".suffix"))
    | throwError "unsupported string suffix"
  let tokens := LongLiteral.insert a [] (LongLiteral.insert b [] ts)
  let some [.declare x _,.rejectIf _ message] := BinaryScript.parse false tokens
    | throwError "unsupported comparison"
  return Lean.toExpr (a,b,ts,x,message)
