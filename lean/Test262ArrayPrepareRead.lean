import Test262ArrayPrepareReceiver

/-!
Capture every assertion. A RangeError refers only to the map result
allocation. Access to the callback's marker is checked after a caught
conversion error.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayPrepare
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
namespace Read

inductive Use where
  | range | invalid | assign | direct | effect

def before : Reader Use := fun t => do
  if let some u := take (raises "RangeError" ++ binding "newArr") t then return (.range,u)
  if let some u := take (raises "TypeError") t then return (.invalid,u)
  if let some u := take (binding "newArr") t then return (.assign,u)
  if let some u := take same t then return (.direct,u)
  return (.effect,t)

def after (use : Use) : Reader Finish := fun t => do
  match use with
  | .range => return (.range,← endRaises t)
  | .invalid =>
    let (v,t) ← bool (← take (same ++ [.word "accessed",.comma]) (← endRaises t))
    return (.invalid v,← endAssertion t)
  | .assign => output (← take [.semi] t)
  | .direct =>
    let (v,t) ← bool (← take [.comma] t)
    return (.direct v,← endAssertion t)
  | .effect => return (.saved true,← assertTrue "testResult" (← take [.semi] t))

def safeUse (pre : Setup) (goal : Finish) : Bool :=
  match goal with
  | .invalid _ => match pre.body with | .mark .. => true | _ => false
  | .saved _ => match pre.body with | .save .. => true | _ => false
  | .range => match pre.receiver.size with | .direct _ => true | _ => false
  | _ => true

def ordinary (t : Tokens) : Option Program := do
  let (pre,t) ← setup t
  let (use,t) ← before t
  let (name,t) ← word (← take [.word "Array",.dot,.word "prototype",.dot] t)
  let m ← method name
  guard (m.folds == pre.fold)
  let t ← take [.dot,.word "call",.lp,.word "obj",.comma,.word "callbackfn"] t
  let (seed,t) ← match take [.comma] t with
    | some u => (small u).map fun (n,v) => (some n,v)
    | none => some (none,t)
  guard (seed.isSome == pre.fold)
  let (goal,t) ← after use (← take [.rp] t)
  guard (safeUse pre goal)
  guard (t.isEmpty || (allFlags pre.fold t &&
    match pre.receiver.size with | .boxed .. => true | _ => false))
  return .ordinary ⟨m,pre.receiver,pre.body,pre.start,seed,goal,!t.isEmpty⟩

end Read

def parse (t : Tokens) := Read.unresolved t <|> Read.ordinary t
end JsProof.Test262.ArrayPrepare
