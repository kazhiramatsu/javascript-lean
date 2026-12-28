import Test262TypedCallbackDetachRead

/-!
Find, findIndex, findLast and findLastIndex over fresh copies of the
same dense literal. Retain the distinction between the original array,
the selected constructor helper factory and a direct constructor call.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedCallbackPredicate
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArrayStates (targetId callbackId firstId secondId target)
open TypedArrayIndex (Sample Prepared Snapshot)
open ByteConversions (Column atIndex)
open ArrayCallback (Method Invocation Trail)
open KeyedTable.Read (take word text datum Reader Atom)
open Assignments (ascii)
open TypedCallback (Call Check Query)
open TypedCallback.Read (family named finish raises simple same method checks logInit
  expected binding index logTest ret close)

open TypedCallbackChange (Step Task Ran)
open TypedCallbackChange (Visit Factories selected selected_mem)
open TypedCallbackDetach (predicate)
open TypedCallbackDetach.Read (strictEqual)
open TypedCallbackChange.Read (ending)
open TypedCallback.Read (nat create)
open TypedCallback (Parts compatible)
abbrev Tokens := Lex.Tokens
def lexAll := TypedCallbackChange.lexAll

inductive Guard where
  | below | above | equal
  deriving Repr, Lean.ToExpr

inductive Test where
  | constant (ret : Datum)
  | conditional (op : Guard) (limit : Nat) (needle : Datum)
  deriving Repr, Lean.ToExpr

structure Trial where
  method : Method
  test : Test
  index : Nat
  replacement : Datum
  expected : Datum
  deriving Repr, Lean.ToExpr

structure Program where
  family : Family
  original : Column
  initial : Column
  method : Method
  captured : Datum
  trials : List Trial
  deriving Repr, Lean.ToExpr

namespace Read

def array (f : Family) : Nat → Reader Column
  | 0,_ => none
  | n+1,t => do
    if let some t := take [.rb] t then return ([],t)
    let (d,t) ← datum t
    guard (compatible f d)
    if let some t := take [.rb] t then return ([d],t)
    let (xs,t) ← array f n (← take [.comma] t)
    return (d::xs,t)

def declaration (f : Family) : Reader (Column × Column) := fun t => do
  let (arr,t) ← array f 15 (← take (binding "arr" ++ [.lb]) t)
  let t ← take [.semi,.word "var",.word "sample",.semi,.word "var",.word "result",
    .semi,.word "sample",.eq] t
  let (initial,t) ← create f t
  return ((arr,initial),← take [.semi] t)

def parameters : Parts := [.word "function",.lp,.word "val",.comma,.word "i",.rp,.lc]

def search : Reader Method := fun t => do
  let (m,t) ← method (← take [.word "sample"] t)
  guard (predicate m)
  return (m,t)

def assignment : Reader (Method × Datum) := fun t => do
  let (m,t) ← search t
  let t ← take (parameters ++ [.word "sample",.lb,.word "i",.rb,.eq,
    .word "arr",.lb,.word "i",.rb,.semi] ++ same ++ [.word "val",.comma]) t
  let (expected,t) ← datum t
  let t ← take [.rc,.rp,.semi,.word "assert",.lp,.word "compareArray",.lp,
    .word "sample",.comma,.word "arr",.rp] (← finish t)
  return ((m,expected),← finish t)

def comparison : Reader Guard := fun t => do
  if let some t := strictEqual t then return (.equal,t)
  if let some t := take [.word "<"] t then return (.below,t)
  return (.above,← take [.word ">"] t)

def write : Reader (Nat × Datum) := fun t => do
  let (i,t) ← index (← take [.word "sample"] t)
  let (d,t) ← datum (← take [.eq] t)
  return ((i,d),← take [.semi] t)

def body : Reader (Test × Nat × Datum) := fun t => do
  if let some t := take simple t then
    let (keyValue,t) ← write t
    let (.give d,t) ← ret false t | none
    return ((.constant d,keyValue),t)
  let t ← take (parameters ++ [.word "if",.lp,.word "i"]) t
  let (op,t) ← comparison t
  let (limit,t) ← nat t
  let (keyValue,t) ← write (← take [.rp,.lc] t)
  let (needle,t) ← datum (← strictEqual (← take [.rc,.word "return",.word "val"] t))
  return ((.conditional op limit needle,keyValue),← take [.semi,.rc] t)

def trial : Reader Trial := fun t => do
  let t ← take [.word "sample",.eq,.word "new",.word "TA",.lp,.word "arr",
    .rp,.semi,.word "result",.eq] t
  let (m,t) ← search t
  let ((test,i,d),t) ← body t
  let (expected,t) ← datum (← take ([.rp,.semi] ++ same ++ [.word "result",.comma]) t)
  return (⟨m,test,i,d,expected⟩,← finish t)

def trials : Nat → Tokens → Option (List Trial)
  | 0,_ => none
  | n+1,t => do
    let (x,t) ← trial t
    if (ending t).isSome then return [x]
    return x::(← trials n t)

end Read

def parse (t : Tokens) : Option Program := do
  let (f,t) ← family t
  let ((arr,init),t) ← Read.declaration f t
  let ((m,want),t) ← Read.assignment t
  return ⟨f,arr,init,m,want,← Read.trials 12 t⟩
end JsProof.Test262.TypedCallbackPredicate
