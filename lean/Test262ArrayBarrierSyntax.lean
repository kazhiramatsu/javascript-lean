import ObjectArrayBlockedLength
import Test262ArrayPrepareObserve
import ObjectArrayCallbackTrace

/-!
A non-strict assignment inside an element getter. The two descriptor
expressions fix which getter is configurable and the exact text key.
Both locations must be existing, distinct numeric elements.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayBarrier
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text datum Reader)
open IteratorCopy.Read (endAssertion)
open IteratorBuild.Read (same)
open IteratorCells.Read (binding)
open IteratorCells.Id (root source global mapFn control expected repeated)
open ArrayCallback (Method Invocation Trail)
open Assign (lengthKey indexKey)
open Iteration
open Assignments (ascii)

open ArrayThis (methodName methodId variableSlot)
open IteratorCells.Id (arrayProto arrayCtor)
open ArrayThis.Read (bool eq3 header returned initBool method)
open ArrayPrepare.Read (small assertTrue)
open IteratorCells.Read (value elements)
open ArrayPrepare.Read (returning)
open IteratorCells.Read (declaration)
open IteratorCells (plain literal)
open ArrayCallback (Event)
open Properties (Fields)

abbrev Tokens := Lex.Tokens
abbrev Parts := List KeyedTable.Read.Atom
def lexAll := IteratorCells.lexAll

inductive Response where
  | constant (b : Bool)
  | branch (yes no : Bool)
  | mark (start next : Bool)
  deriving Lean.ToExpr, Repr

structure Handler where
  folds : Bool
  inspect : Option (Nat × Datum)
  response : Response
  deriving Lean.ToExpr, Repr

structure Getters where
  fixed : Nat
  retained : Datum
  trigger : Nat
  requested : Nat
  exit : Datum
  deriving Lean.ToExpr, Repr

inductive Goal where
  | truth
  | marker
  | same (b : Bool)
  | mapped (n i : Nat) (x : Datum)
  deriving Lean.ToExpr, Repr

structure Program where
  input : IteratorCells.Elements
  defs : Getters
  cb : Handler
  method : Method
  seed : Option Datum
  goal : Goal
  deriving Lean.ToExpr, Repr

namespace Read

def index : Reader Nat := fun t => do
  let (s,t) ← text t
  let some i := (Key.string s).arrayIndex | none
  return (i,t)

def definition : Reader Nat := fun t => do
  let (i,t) ← index (← take [.word "Object",.dot,.word "defineProperty",.lp,
    .word "arr",.comma] t)
  let t ← take [.comma,.lc,.word "get",.colon,.word "function",.lp,.rp,.lc] t
  return (i,t)

def endDefinition (config : Bool) : Reader Datum := fun t => do
  let (d,t) ← value (← returned t)
  let (b,t) ← bool (← take [.semi,.rc,.comma,.word "configurable",.colon] t)
  guard (decide (b = config))
  return (d,← take [.rc,.rp,.semi] t)

def definitions (length : Nat) : Reader Getters := fun t => do
  let (fixed,t) ← definition t
  let (x,t) ← endDefinition false t
  let (trigger,t) ← definition t
  let (n,t) ← small (← take [.word "arr",.dot,.word "length",.eq] t)
  let (y,t) ← endDefinition true (← take [.semi] t)
  guard (decide (fixed < length ∧ trigger < length ∧ fixed ≠ trigger ∧ n ≤ fixed))
  return (⟨fixed,x,trigger,n,y⟩,t)

def formals : Reader (Bool × String) := fun t => do
  if let some u := take (header false) t then return ((false,"val"),u)
  if let some u := take (header true) t then return ((true,"curVal"),u)
  let t ← take [.word "function",.word "callbackfn",.lp,.word "accum",.comma,.word "val",
    .comma,.word "idx",.comma,.word "obj",.rp,.lc] t
  return ((true,"val"),t)

def response (start : Option Bool) : Reader Response := fun t => do
  if let some b := start then
    let (next,t) ← bool (← take [.word "testResult",.eq] t)
    return (.mark b next,← take [.semi,.rc,.rc] t)
  let (yes,t) ← returning t
  let (no,t) ← returning (← take [.rc,.word "else",.lc] t)
  return (.branch yes no,← take [.rc,.rc] t)

def handler : Reader Handler := fun t => do
  let save := initBool "testResult" t
  let ((fold,name),t) ← formals ((save.map Prod.snd).getD t)
  if let some (b,t) := returning t then
    guard save.isNone
    return (⟨fold,none,.constant b⟩,← take [.rc] t)
  let (i,⟨.logical .andOp,_,_⟩::t) ← small
    (← eq3 (← take [.word "if",.lp,.word "idx"] t)) | none
  let (d,t) ← value (← eq3 (← take [.word name] t))
  let (a,t) ← response (save.map Prod.fst) (← take [.rp,.lc] t)
  return (⟨fold,some (i,d),a⟩,t)

end Read
end JsProof.Test262.ArrayBarrier
