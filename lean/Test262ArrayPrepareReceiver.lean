import Test262ArrayPrepareSyntax

/-!
Limit numeric object keys to own array-index properties without
duplicates. Conversion functions have separate, declared storage and
a return statement with no intervening line terminator.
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

def functionBody (name slot : String) : Reader Bool := fun t => do
  let (v,t) ← bool (← take [.word name,.colon,.word "function",.lp,.rp,.lc,.word slot,.eq] t)
  return (v,← returned (← take [.semi] t))

def stringResult : Reader (Option Text) := fun t => do
  match text t with
  | some (s,u) => return (some s,u)
  | none => return (none,← take [.lc,.rc] t)

def width (fold : Bool) : Reader Size := fun t => do
  if let some (n,u) := small t then return (.direct n,u)
  let (a,t) ← functionBody "valueOf" (names fold).1 (← take [.lc] t)
  let (b,t) ← functionBody "toString" (names fold).2 (← take [.lc,.rc,.semi,.rc,.comma] t)
  let (answer,t) ← stringResult t
  return (.boxed a b answer,← take [.semi,.rc,.rc] t)

def pair : Reader (Nat × Nat) := fun t => do
  let (i,t) ← small t
  guard (i < Arrays.maxLength)
  let (x,t) ← small (← take [.colon] t)
  return ((i,x),← take [.comma] t)

def sourceOf (fold : Bool) : Reader Receiver := fun t => do
  let ((i,x),t) ← pair (← take (binding "obj" ++ [.lc]) t)
  let (y,t) ← match pair t with
    | some ((j,z),u) => if j = i + 1 then some (some z,u) else none
    | none => some (none,t)
  let (len,t) ← width fold (← take [.word "length",.colon] t)
  return (⟨i,x,y,len⟩,← take [.rc,.semi] t)

def checkStart (b : Body) (slot : Option String) : Bool :=
  match b with
  | .save _ => slot == some "testResult"
  | .mark .. => slot == some "accessed"
  | _ => slot.isNone

def slot : Reader (Option (String × Bool)) := fun t =>
  match initBool "accessed" t with
  | some (b,r) => some (some ("accessed",b),r)
  | none =>
    match initBool "testResult" t with
    | some (b,r) => some (some ("testResult",b),r)
    | none => some (none,t)

structure Setup where
  receiver : Receiver
  body : Body
  start : Option Bool
  fold : Bool

def setup : Reader Setup := fun t => do
  let (init,t) ← slot t
  let fold := (take (binding (names true).1) t).isSome
  let early := initialized fold t
  let (b,t) ← callback fold ((early.map Prod.snd).getD t)
  guard (checkStart b (init.map Prod.fst))
  let late := if early.isSome then none else initialized fold t
  let (o,t) ← sourceOf fold ((late.map Prod.snd).getD t)
  let sz ← match o.size,(early <|> late).map Prod.fst with
    | .direct n,none => some (Size.direct n)
    | .boxed a b ans,some (false,false) => some (Size.boxed a b ans)
    | _,_ => none
  return (⟨{o with size:=sz},b,init.map Prod.snd,fold⟩,t)

def assertTrue (name : String) (t : Tokens) : Option Tokens := do
  endAssertion (← take [.word "assert",.lp,.word name] t)

def allFlags (fold : Bool) (t : Tokens) : Bool :=
  (assertTrue (names fold).1 t >>= assertTrue (names fold).2).any List.isEmpty

def output : Reader Finish := fun t => do
  let (n,t) ← small (← take (same ++ [.word "newArr",.dot,.word "length",.comma]) t)
  let t ← endAssertion t
  match take (same ++ [.word "newArr",.lb,.decimal 0,.rb,.comma]) t with
  | none => return (.length n none,t)
  | some t =>
    let (v,t) ← small t
    return (.length n (some v),← endAssertion t)

end Read
end JsProof.Test262.ArrayPrepare
