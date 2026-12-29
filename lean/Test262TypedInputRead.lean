import ObjectTypedInputRun
import Test262TypedStaticGate
import Test262GeneratorControlFlow

/-!
Array-like, function and generator sources. Only the passthrough helper
is admitted, with the actual error constructor recorded on each call.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedInput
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
open TypedArrays.ObjectInput (Constructs evaluate)
open Assignment.Closing (Hooks)
open Keyed.Constructor (nextKey doneKey valueKey)
open Assign (lengthKey)
open TypedStaticGate (State Event Memory iteratorKey ordinary errorObject emit exception
  unsupported fresh thrown Threw)

abbrev Tokens := Lex.Tokens
def lexAll := TypedCallback.lexAll

inductive Source where
  | getter | size | symbol | invalid | iterator
  deriving DecidableEq, Repr, Lean.ToExpr

inductive Write where
  | none | object | boolean | number
  deriving DecidableEq, Repr, Lean.ToExpr

structure Attempt where
  write : Write
  testError : Bool
  deriving Repr, Lean.ToExpr

structure Program where
  family : Family
  source : Source
  calls : List Attempt
  deriving Repr, Lean.ToExpr

namespace Read

def getter (k : Parts) : Parts :=
  [.word "Object",.dot,.word "defineProperty",.lp,.word "obj",.comma] ++ k ++
  [.comma,.lc,.word "get",.lp,.rp,.lc] ++ thrower ++ [.rc,.rc,.rp,.semi]

def fn : Parts := binding "obj" ++ simple ++ [.rc,.semi]
def symbol : Parts := [.word "Symbol",.dot,.word "iterator"]

def source : Reader Source := fun t => do
  if let some u := take fn t then
    if let some v := take (getter symbol) u then return (.getter,v)
    return (.invalid,u)
  if let some u := take (binding "obj" ++ [.lc,.rc,.semi] ++ getter [.str (ascii "length")]) t then
    return (.size,u)
  if let some u := take (binding "obj" ++ [.lc,.word "length",.colon,.word "Symbol",.lp,
      .str (ascii "1"),.rp,.rc,.semi]) t then return (.symbol,u)
  return (.iterator,t)

def check : Reader Bool := fun t => do
  let (e,t) ← word (← take [.word "assert",.dot,.word "throws",.lp] t)
  guard (e = "Test262Error" ∨ e = "TypeError")
  let t ← take ([.comma] ++ simple ++ [.word "new",.word "TA",.lp,.word "obj",.rp,.semi,.rc]) t
  return (e == "Test262Error",← finish t)

def setting : Parts := [.word "obj",.lb] ++ symbol ++ [.rb,.eq]

def written (w : Write) (parts : Parts) : Reader Attempt := fun t => do
  let (flag,t) ← check (← take (setting ++ parts ++ [.semi]) t)
  return (⟨w,flag⟩,t)

def calls (s : Source) : Reader (List Attempt) := fun t => do
  if s = .invalid then
    let (a,t) ← written .object [.lc,.rc] t
    let (b,t) ← written .boolean [.word "true"] t
    let (c,t) ← written .number [.decimal 42] t
    return ([a,b,c],t)
  let t ← if s = .iterator then do
    let ⟨.decimal 0,_,false⟩::t ← take (binding "obj" ++ [.lp,.word "function",.word "*",.lp,
      .rp,.lc,.word "yield"]) t | none
    take ([.semi] ++ thrower ++ [.rc,.rp,.lp,.rp,.semi]) t
  else some t
  let (test,t) ← check t
  return ([⟨.none,test⟩],t)

end Read

def parse (t : Tokens) : Option Program := do
  let (s,t) ← Read.source t
  let (family,t) ← TypedCtorProto.Read.family t
  let (calls,t) ← Read.calls s t
  let [] ← take ending t | none
  return ⟨family,s,calls⟩
end JsProof.Test262.TypedInput
