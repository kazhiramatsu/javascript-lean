import Test262ArrayOrderSyntax

/-!
Literal and named receivers, independent result checks, optional
counters and explicit initial values. The parser keeps every output
index in source order, including repeated assertions.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayOrder
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text datum Reader)
open IteratorCopy.Read (endAssertion)
open IteratorBuild.Read (same)
open IteratorCells (State Memory plain literal realm)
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
open IteratorMutate (setValue assigned)
open ArrayThis (checkedField checked_get)
open ArrayPrepare (installed available functionProto callId)
open ArrayPrepare.Read (returning)
open IteratorCells.Read (declaration)
open Compound.ArithmeticNumber (sum)
namespace Read

inductive Capture where
  | ignored | direct | same | saved (name : String)

def capture : Reader Capture := fun t => do
  if let some u := take [.word "assert",.lp] t then return (.direct,u)
  if let some u := take same t then return (.same,u)
  if let some u := take (binding "testResult") t then return (.saved "testResult",u)
  if let some u := take (binding "newArr") t then return (.saved "newArr",u)
  return (.ignored,t)

def size (x : String) : Reader Nat := fun t => do
  let (n,t) ← small (← take (same ++ [.word x,.dot,.word "length",.comma]) t)
  return (n,← endAssertion t)

def slotChecks (x : String) : Nat → Reader (List (Nat × Bool))
  | 0,_ => none
  | n+1,t => do
    let some u := take (same ++ [.word x,.lb]) t | return ([],t)
    let (i,u) ← small u
    let (b,u) ← bool (← take [.rb,.comma] u)
    let (xs,u) ← slotChecks x n (← endAssertion u)
    return ((i,b)::xs,u)

def assertions (c : Capture) (hasResult : Bool) : Reader Goal := fun t => do
  match c with
  | .direct => return (.truth,← endAssertion t)
  | .same =>
    let (b,t) ← bool (← take [.comma] t)
    return (.same b,← endAssertion t)
  | .saved x =>
    let (n,t) ← size x (← take [.semi] t)
    let (xs,t) ← slotChecks x 14 t
    return (.slots n xs,t)
  | .ignored =>
    guard hasResult
    return (.result,← assertTrue "result" (← take [.semi] t))

def count (t : Tokens) : Option Nat := do
  let (n,t) ← small (← take (same ++ [.word "called",.comma]) t)
  let [] ← endAssertion t | none
  return n

def finish (enabled : Bool) (t : Tokens) : Option (Option Nat) := do
  if enabled then return some (← count t)
  guard t.isEmpty
  return none

def argument : Reader (Option Datum) := fun t => do
  if let some u := take [.rp] t then return (none,u)
  let (arg,t) ← value (← take [.comma] t)
  return (some arg,← take [.rp] t)

def receiver (name : Option IteratorCells.Elements) : Reader IteratorCells.Elements := fun t => do
  if let some xs := name then return (xs,← take [.word "arr"] t)
  elements 12 (← take [.lb] t)

def call (t : Tokens) := ArrayThis.Read.call t

def keys (t : Tokens) : Option Program := do
  let named := declaration "arr" t
  let (a,t) ← initial 4 {} ((named.map Prod.snd).getD t)
  let right := named.isSome
  let fold := right || (take (header true) t).isSome
  let (monitor,t) ← monitor a right fold t
  let (c,t) ← capture t
  let (items,t) ← receiver (named.map Prod.fst) t
  let (m,t) ← call t
  guard (decide (m.folds = fold ∧ m.descending = right))
  let (arg,t) ← argument t
  guard (fold || arg.isNone || decide (arg = some .undef))
  let (goal,t) ← assertions c a.result.isSome t
  let endCount ← finish a.count.isSome t
  return ⟨items,m,arg,.keys a monitor,goal,endCount⟩

def countdown (t : Tokens) : Option Program := do
  let (items,t) ← declaration "arr" t
  let t ← take (binding "lastIdx" ++ [.word "arr",.dot,.word "length",.minus,.decimal 1,.semi]) t
  let (a,t) ← initBool "accessed" t
  let (r,t) ← initBool "result" t
  let (entered,t) ← bool (← take (header true ++ [.word "accessed",.eq]) t)
  let (error,t) ← save (← take [.semi,.word "if",.lp,.word "lastIdx",.word "!==",.word "idx",
    .rp,.lc] t)
  let t ← post "--" (← take [.rc,.word "else",.lc,.word "lastIdx"] t)
  let (m,t) ← call (← take [.rc,.rc,.word "arr"] t)
  guard (decide (m = .reduceRight))
  let (arg,t) ← argument t
  let t ← assertTrue "result" (← take [.semi] t)
  let [] ← assertTrue "accessed" t | none
  return ⟨items,m,arg,.countdown a r entered error,.resultAccess,none⟩

end Read

def parse (t : Tokens) := Read.countdown t <|> Read.keys t
end JsProof.Test262.ArrayOrder
