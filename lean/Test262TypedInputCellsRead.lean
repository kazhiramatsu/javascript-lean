import ObjectTypedInputSim
import Test262TypedInput
import Test262TypedStaticStoreBytes

/-!
Read the actual source properties, including holes. Preserve whether
the helper initializes the prefix with BigInt zeros before construction.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedInputCells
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

abbrev Tokens := Lex.Tokens
def lexAll := TypedCallback.lexAll

inductive Hazard where
  | getter | object | symbol
  deriving DecidableEq, Repr, Lean.ToExpr

structure Program where
  family : Family
  hazard : Hazard
  length : Nat
  initialized : Bool
  testError : Bool
  deriving Repr, Lean.ToExpr

def Program.big (p : Program) := decide (p.family = .big)

namespace Read

def property : Reader Hazard := fun t => do
  let t ← take [.str (ascii "2"),.colon] t
  if let some t := take [.word "Symbol",.lp,.str (ascii "1"),.rp] t then return (.symbol,t)
  return (.object,← take ([.lc,.word "valueOf",.lp,.rp,.lc] ++ thrower ++ [.rc,.rc]) t)

def seeds : Parts := [.word "obj",.lb,.decimal 0,.rb,.eq,.bigint 0,.semi,
  .word "obj",.lb,.decimal 1,.rb,.eq,.bigint 0,.semi]

def literal : Reader (Hazard × Nat) := fun t => do
  let t ← take (binding "obj" ++ [.lc]) t
  if let some (x,t) := property t then
    let (n,t) ← nat (← take [.comma,.word "length",.colon] t)
    return ((x,n),← take [.rc,.semi] t)
  let (n,t) ← nat (← take [.word "length",.colon] t)
  return ((.getter,n),← take ([.rc,.semi] ++ TypedInput.Read.getter [.str (ascii "2")]) t)

end Read

def parse (t : Tokens) : Option Program := do
  let ((x,n),t) ← Read.literal t
  let (f,t) ← TypedCtorProto.Read.family t
  let (initialized,t) := match take Read.seeds t with
    | none => (false,t)
    | some u => (true,u)
  let (err,t) ← TypedInput.Read.check t
  let [] ← take ending t | none
  return ⟨f,x,n,initialized,err⟩
end JsProof.Test262.TypedInputCells
