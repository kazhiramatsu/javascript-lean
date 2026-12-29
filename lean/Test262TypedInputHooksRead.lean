import Test262TypedInputCells
import Test262ForOfResizeCodec

/-!
The sample is an Int8Array with own conversion methods. Preserve dispatch
order and error classes separately from every counter assertion. The
first item is parsed using the literal kind of the constructor family.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedInputHooks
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
open TypedStaticGate.Id (arrayProto valueOf method list)
open Iteration.Indexed (Cursor)
open ArraySearch (limit)

abbrev Tokens := Lex.Tokens
def lexAll := TypedCallback.lexAll

inductive Hooks where
  | exotic (abrupt : Bool)
  | ordinary (abrupt : Bool)
  | direct
  deriving Repr, Lean.ToExpr, DecidableEq

structure Program where
  family : Family
  hooks : Hooks
  earlier : Nat
  testError : Bool
  counts : List Nat
  deriving Repr, Lean.ToExpr

def Program.big (p : Program) := decide (p.family = .big)

def literal (big : Bool) (n : Nat) : Datum :=
  if big then .big (Int.ofNat n) else .number (.ofNat n)

def Program.first (p : Program) := literal p.big p.earlier

def Hooks.names : Hooks → List String
  | .exotic _ => ["toPrimitive","valueOf"]
  | .ordinary _ => ["valueOf","toString"]
  | .direct => ["valueOf"]

namespace Read

def sample : Parts := binding "sample" ++
  [.word "new",.word "Int8Array",.lp,.decimal 1,.rp,.semi]

def counter (s : String) : Parts := binding s ++ [.decimal 0,.semi]

def field (s : String) : Parts :=
  if s = "toPrimitive" then
    [.word "sample",.lb,.word "Symbol",.dot,.word "toPrimitive",.rb]
  else [.word "sample",.dot,.word s]

def hook (s : String) (t : Tokens) : Option Tokens := do
  increment s (← take (field s ++ [.eq] ++ simple) t)

def result : Reader Bool := fun t => do
  if let some t := take thrower t then return (true,← take [.rc,.semi] t)
  return (false,← take [.word "return",.lc,.rc,.semi,.rc,.semi] t)

def setup : Reader Hooks := fun t => do
  if let some t := take (counter "toPrimitive" ++ counter "valueOf") t then
    let (abrupt,t) ← result (← hook "toPrimitive" t)
    let t ← hook "valueOf" t
    return (.exotic abrupt,← take [.rc,.semi] t)
  let t ← take (counter "valueOf") t
  if let some t := take (counter "toString") t then
    let (false,t) ← result (← hook "valueOf" t) | none
    let (abrupt,t) ← result (← hook "toString" t)
    return (.ordinary abrupt,t)
  let (true,t) ← result (← hook "valueOf" t) | none
  return (.direct,t)

def operand (f : Family) : Reader Nat
  | ⟨.decimal n,_,_⟩::t => if f = .numeric then some (n,t) else none
  | ⟨.bigint (.ofNat n),_,_⟩::t => if f = .big then some (n,t) else none
  | _ => none

def construct (f : Family) : Reader (Nat × Bool) := fun t => do
  let (err,t) ← word (← take [.word "assert",.dot,.word "throws",.lp] t)
  guard (err = "TypeError" ∨ err = "Test262Error")
  let (n,t) ← operand f (← take ([.comma] ++ simple ++ [.word "new",.word "TA",.lp,
    .word "makeCtorArg",.lp,.lb]) t)
  let t ← take [.comma,.word "sample",.rb,.rp,.rp,.semi,.rc] t
  return ((n,err == "Test262Error"),← finish t)

def assertions : List String → Reader (List Nat)
  | [] => fun t => some ([],t)
  | name::rest => fun t => do
    let (n,t) ← nat (← take (same ++ [.word name,.comma]) t)
    let (ns,t) ← assertions rest (← finish t)
    return (n::ns,t)

end Read

def parse (t : Tokens) : Option Program := do
  let (f,t) ← TypedCallback.Read.family t
  let (hooks,t) ← Read.setup (← take Read.sample t)
  let ((n,test),t) ← Read.construct f t
  let (counts,t) ← Read.assertions hooks.names t
  let [] ← take [.rc,.rp,.semi] t | none
  return ⟨f,hooks,n,test,counts⟩
end JsProof.Test262.TypedInputHooks
