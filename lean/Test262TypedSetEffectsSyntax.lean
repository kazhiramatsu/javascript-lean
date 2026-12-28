import Test262TypedSetStoreReceiver
import Test262NumberText

/-!
The ordinary source can throw from a getter or return an object whose
valueOf throws. Successful getters can change other data properties,
record the current target or detach it. All bindings are local.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSetEffects
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArraySetup (factories)
open TypedArrayStates (Layout targetId target bufferId)
open TypedArrayIndex (Sample Prepared)
open ByteConversions (Column atIndex)
open KeyedTable.Read (take word text datum Reader)
open Assignments (ascii)
open TypedCallback (Parts)
open TypedCallback.Read (binding raises simple same finish nat increment)
open TypedArrays.Transfer (Context End Ops Runs Status Info Phase)
open TypedArrays.Species (number)
open Assign (lengthKey indexKey)


open TypedSetGate (isBig)
open TypedSetGate.Id (first obj thrower valueOf)
open TypedSetStore (Edit Edits image)
open TypedSetGate.Read (create literal endOf)
abbrev Tokens := Lex.Tokens
def lexAll := TypedCallback.lexAll

inductive Hook where
  | fail | observe (index : Nat) (value : Datum)
  | rewrite (changes : List (Nat × Datum)) (value : Datum)
  | cut | mark (value : Datum)
  deriving Repr, Lean.ToExpr

structure Source where
  size : Nat
  fields : List (Nat × V)
  getters : List (Nat × Hook)
  deriving Repr, Lean.ToExpr

inductive Expect where
  | raised (type : Bool) (cells : Column)
  | cells (result : Column)
  | order (result log : Column)
  | later (seen : Bool) (bytes offset size : Nat)
  deriving Repr, Lean.ToExpr

structure Program where
  family : Family
  initial : Column
  source : Source
  offset : V
  expect : Expect
  deriving Repr, Lean.ToExpr

def Program.late (p : Program) : Bool :=
  match p.expect with
  | .later .. => true
  | _ => false

namespace Read

def index : Reader Nat := fun t => do
  if let some (n,t) := nat t then
    guard (n < 10)
    return (n,t)
  let ([u],t) ← text t | none
  guard (48 ≤ u ∧ u < 58)
  return (u-48,t)

def nested : Parts := [.lc,.word "valueOf",.colon] ++ simple ++ TypedCtorBuffer.Read.thrower ++ [.rc,.rc]

def field : Reader V := fun t => do
  if let some t := take TypedSetGate.Read.symbol t then
    return (.symbol TypedSetGate.Id.symbol,t)
  if let some t := take nested t then return (.object first,t)
  let (v,t) ← datum t
  return (.primitive v,t)

def fields : Nat → Reader (List (Nat × V))
  | 0,_ => none
  | n+1,t => do
    if let some t := take [.rc,.semi] t then return ([],t)
    let (i,t) ← index (← take [.comma] t)
    let (x,t) ← field (← take [.colon] t)
    let (xs,t) ← fields n t
    guard (!xs.any fun a => decide (a.1 = i ∨ (a.2 = x ∧ (x = .object first ∨
      x = .symbol TypedSetGate.Id.symbol))))
    return ((i,x)::xs,t)

def header : Reader (Nat × List (Nat × V)) := fun t => do
  let (n,t) ← nat (← take (binding "obj" ++ [.lc,.word "length",.colon]) t)
  guard (n ≤ 10)
  let (xs,t) ← fields 11 t
  return ((n,xs),t)

def fail : Reader Hook := fun t => do
  let t ← take [.word "throw",.word "new",.word "Test262Error",.lp] t
  let t := ((text t).map Prod.snd).getD t
  return (.fail,← take [.rp,.semi] t)

def result : Reader Datum := fun t => do
  let (x,t) ← datum (← take [.word "return"] t)
  return (x,← take [.semi] t)

def changes : Nat → Reader (List (Nat × Datum))
  | 0,_ => none
  | n+1,t => do
    let some t := take [.word "obj",.lb] t | return ([],t)
    let (i,t) ← nat t
    let (x,t) ← datum (← take [.rb,.eq] t)
    let (rest,t) ← changes n (← take [.semi] t)
    return ((i,x)::rest,t)

def observe : Reader Hook := fun t => do
  let push : Parts := [.word "calls",.dot,.word "push",.lp]
  let (i,t) ← nat (← take push t)
  let t ← take ([.rp,.semi] ++ push ++ [.word "sample",.dot,.word "join",.lp,.rp,.rp,.semi]) t
  let (v,t) ← result t
  return (.observe i v,t)

def cut : Parts := [.word "$DETACHBUFFER",.lp,.word "sample",.dot,.word "buffer",.rp,.semi]

def getter : Reader Nat := fun t => do
  let (i,t) ← index (← take [.word "Object",.dot,.word "defineProperty",.lp,.word "obj",.comma] t)
  return (i,← take ([.comma,.lc,.word "get",.colon] ++ simple) t)

def done (t : Tokens) := take [.rc,.rc,.rp,.semi] t

def regular (logs : Bool) (xs : List (Nat × V)) : Reader Hook := fun t => do
  if let some a := fail t then return a
  if logs then return ← observe t
  let (ys,t) ← changes 11 t
  guard (ys.all fun y => xs.any fun x => decide (x.1 = y.1))
  let (v,t) ← result t
  return (.rewrite ys v,t)

def handlers (logs : Bool) (xs : List (Nat × V)) : Nat → Reader (List (Nat × Hook))
  | 0,_ => none
  | n+1,t => do
    let some (i,t) := getter t | return ([],t)
    let (op,t) ← regular logs xs t
    let (rest,t) ← handlers logs xs n (← done t)
    guard (!xs.any (fun x => decide (x.1 = i)) && !rest.any (fun x => decide (x.1 = i)))
    return ((i,op)::rest,t)

end Read
end JsProof.Test262.TypedSetEffects
