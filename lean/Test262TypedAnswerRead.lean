import Test262TypedAnswerBatch

/-!
Exact helper and assertion syntax. A counter is read only after an
explicit reset. Assignment to the result binding is required at every
call, and the line after return cannot begin a new statement.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedAnswer
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArrayIndex (Snapshot)
open ByteConversions (Column atIndex)
open DataViews (Bytes)
open KeyedTable.Read (take word text datum Reader)
open Assignments (ascii)
open TypedCallback (Parts FamilyZero)
open TypedCallback.Read (binding same raises finish method family)
open TypedArrayStates (Layout target targetId bufferId callbackId)
open TypedArrayBrands (Entry resolve enter)
open TypedSpan (Every every)
open TypedCtorNew (Source Made)
open TypedArrays.Callback (Plan Traversal)
open ArrayCallback (Method Invocation Trail Event)

namespace Read

def cells : Nat → Reader Column
  | 0,_ => none
  | n+1,t => do
    if let some t := take [.rb] t then return ([],t)
    let (x,t) ← datum t
    if let .number _ := x then pure () else if let .big _ := x then pure () else none
    if let some t := take [.rb] t then return ([x],t)
    let (xs,t) ← cells n (← take [.comma] t)
    return (x::xs,t)

def ctor : Parts := [.word "new",.word "TA",.lp,.word "makeCtorArg",.lp]

def seed : Reader Seed := fun t => do
  let t ← take ctor t
  if let some t := take [.lb] t then
    let (xs,t) ← cells 9 t
    return (.list xs,← take [.rp,.rp] t)
  let (n,t) ← TypedCallback.Read.nat t
  return (.count n,← take [.rp,.rp] t)

def sample (name : String) : Reader Seed := fun ts => do
  let (x,t) ← seed (← take (binding name) ts)
  return (x,← take [.semi] t)

def endAll : Parts := [.rc,.rp,.semi]
def block : Parts := [.word "function",.lp,.rp,.lc]

def ret (t : Tokens) : Option Tokens := do
  let (a::rest) ← take [.word "return"] t | none
  guard (!a.line)
  return a::rest

def assertValue (name : String) : Reader V := fun t => do
  let (x,t) ← datum (← take (same ++ [.word name,.comma]) t)
  return (.primitive x,← finish t)

def assertCount : Reader Nat := fun t => do
  let (n,t) ← TypedCallback.Read.nat (← take (same ++ [.word "called",.comma]) t)
  return (n,← finish t)

def checks (counted : Bool) : Reader (V × Option Nat) := fun t => do
  if !counted then
    let (v,t) ← assertValue "result" t
    return ((v,none),t)
  if let some (n,t) := assertCount t then
    let (v,t) ← assertValue "result" t
    return ((v,some n),t)
  let (v,t) ← assertValue "result" t
  let (n,t) ← assertCount t
  return ((v,some n),t)

def literal : Reader Body := fun t => do
  if let some t := take [.lc,.rc] t then return (.fresh false,t)
  if let some t := take [.word "Symbol",.lp] t then
    let (_,t) ← text t
    return (.fresh true,← take [.rp] t)
  let (d,t) ← datum t
  return (.fixed (.primitive d),t)

def test (counted : Bool) : Reader Body := fun t => do
  if let some t := take block t then
    let t ← (if counted then TypedCallback.Read.increment "called" t else some t)
    return ← literal (← ret t)
  guard counted
  let t ← take [.word "function",.lp,.word "val",.rp,.lc] t
  let t ← ret (← TypedCallback.Read.increment "called" t)
  let ⟨.equal true false,_,_⟩::t ← take [.word "val"] t | none
  let (x,t) ← datum t
  return (.matchArg x,t)

def search : Method → Bool
  | .find | .findIndex | .findLast | .findLastIndex => true
  | _ => false

def trial (counted : Bool) : Reader Trial := fun t => do
  let (m,t) ← method (← take [.word "result",.eq,.word "sample"] t)
  guard (search m)
  let (body,t) ← test counted t
  let ((expected,count),t) ← checks counted (← take [.semi,.rc,.rp,.semi] t)
  return (⟨m,body,expected,count,none⟩,t)

def reset : Parts := [.word "called",.eq,.decimal 0,.semi]

def rest : Nat → Tokens → Option (List Trial)
  | 0,_ => none
  | n+1,t => do
    if let some [] := take endAll t then return []
    if let some t := take reset t then
      let (c,t) ← trial true t
      return c :: (← rest n t)
    let (c,t) ← trial false t
    return c :: (← rest n t)

def find (ts : Tokens) : Option Batch := do
  let (x,t) ← sample "sample" ts
  let t ← take [.word "var",.word "called"] t
  let t ← take [.comma,.word "result",.semi,.word "called",.eq,.decimal 0,.semi] t <|>
    take [.eq,.decimal 0,.semi,.word "var"] t
  let (c,t) ← trial true t
  return ⟨x,c :: (← rest 12 t)⟩

end Read
end JsProof.Test262.TypedAnswer
