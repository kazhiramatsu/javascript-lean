import Test262TypedInputHooks
import Test262TypedSetBigIntStep

/-!
Parse both constructor families and each per-index assertion. A power
expression carries no guessed floating-point result. Only a TypeError
claim may consume that expression in the rejection fragment.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedInputBig
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Factory Features Visits)
open KeyedTable.Read (take word text datum Reader)
open Assignments (ascii)
open TypedCallback (Parts)
open TypedCallback.Read (binding raises simple same finish nat increment)
open TypedCtorProto.Read (ending)
open TypedCtorBuffer.Read (thrower)
open TypedArrays.Static (Frame Phase End)
open TypedArrays.ObjectInput (Constructs evaluate Compatible)
open Assign (lengthKey indexKey)
open TypedStaticGate (iteratorKey ordinary errorObject)
open TypedStaticGate.Id (typed customProto src iter getter record openIt next)
open TypedInput (request)
open ByteConversions (Column)
open TypedStaticStore (Committed commit)
open TypedColumn (normalize lane)
open TypedInputCells (State Memory Event Place Stored Raised raised compatible ops base emit
  exception unsupported member caught stored)
open TypedInputHooks (Shape Stage route)
open TypedSetBigInt (Command Answer)
open TypedSetGate.Read (literal)
open TypedSetBigInt.Read (tests value power nextLine)

abbrev Tokens := Lex.Tokens
def lexAll := TypedCallback.lexAll

structure Program where
  calls : List Command
  deriving Repr, Lean.ToExpr

structure Direct where
  kind : Element
  items : List V
  expected : Column
  deriving Repr, Lean.ToExpr

namespace Read

def openCtor : Parts := [.word "new",.word "TA",.lp,.word "makeCtorArg",.lp,.lb]

def failed (symbol syntaxError : Bool) : Reader Command := fun t => do
  let t ← take openCtor t
  let (cmd,t) ← match take power t with
    | some t => do
      guard (!syntaxError)
      pure (Command.power,t)
    | none => do
      let (v,t) ← value symbol t
      pure (Command.set [v] (if syntaxError then .syntaxError else .typeError),t)
  let t ← take [.rb,.rp,.rp,.semi,.rc] t
  return (cmd,← finish t)

def command (symbol : Bool) : Reader Command := fun t => do
  if let some t := take (raises "TypeError") t then return ← failed symbol false t
  if let some t := take (raises "SyntaxError") t then return ← failed symbol true t
  let (xs,t) ← literal 11 (← take (binding "typedArray" ++ openCtor) t)
  guard (!xs.isEmpty)
  let (ys,t) ← tests 0 xs.length (← take [.rp,.rp,.semi] t)
  return (.set (xs.map Objects.Value.primitive) (.values ys),t)

def commands (symbol : Bool) : Nat → Tokens → Option (List Command)
  | 0,_ => none
  | n+1,t => do
    if let some [] := take [.rc,.rp,.semi] t then return []
    let (c,t) ← command symbol t
    return c::(← commands symbol n t)

def direct (t : Tokens) : Option Direct := do
  let (xs,t) ← literal 11 (← take (binding "vals" ++ [.lb]) t)
  guard (!xs.isEmpty)
  let (ctor,t) ← word (← take ([.semi] ++ binding "typedArray" ++ [.word "new"]) t)
  let e ← match ctor with
    | "BigInt64Array" => some Element.bigInt64
    | "BigUint64Array" => some Element.bigUint64
    | _ => none
  let t ← take [.lp,.word "vals",.rp,.semi] t
  let (ys,[]) ← tests 0 xs.length t | none
  return ⟨e,xs.map Objects.Value.primitive,ys⟩

end Read

def parse (t : Tokens) : Option Program := do
  let symbol := take TypedSetBigInt.Read.symbol t
  let tail := match symbol with
    | some t => nextLine "testWithBigIntTypedArrayConstructors" t
    | none => some t
  let (.big,t) ← TypedCallback.Read.family (← tail) | none
  return ⟨← Read.commands symbol.isSome 11 t⟩
end JsProof.Test262.TypedInputBig
