import Test262TypedWithLoop
import Test262TypedRangeRealm

/-!
A closed helper callback with one typed receiver and ordered calls.
Numeric assertions, order logs and caught exceptions have disjoint shapes.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedWith
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArrayIndex (Snapshot)
open ByteConversions (Column atIndex)
open DataViews (Bytes History Encoding Update Admits replay)
open KeyedTable.Read (take word text datum Reader)
open Assignments (ascii)
open TypedCallback (Parts)
open TypedCallback.Read (binding same raises finish)
open TypedArrays.Replacement (Plan Checked plan)
open TypedColumn (normalize Writes Normalized)

open TypedSearch (Data)
open KeyedTable.Read (Atom)

abbrev Tokens := Lex.Tokens
def lexAll := TypedCallback.lexAll

inductive Area where
  | calls | values
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Mode where
  | plain | order | abrupt
  deriving Repr, DecidableEq, Lean.ToExpr

structure Call where
  offset : V
  value : V
  result : Option Column
  deriving Repr, Lean.ToExpr

structure Program where
  area : Area
  mode : Mode
  source : Data
  calls : List Call
  deriving Repr, Lean.ToExpr

namespace Read

def group : Parts := [.word "testWithTypedArrayConstructors",.lp,.lp,.word "TA",
  .comma,.word "makeCtorArg",.rp]

def arrow (t : Tokens) : Option Tokens := do
  let ⟨.word "=>",_,false⟩::t ← take group t | none
  take [.lc] t

def ordinary (t : Tokens) : Option Tokens := do
  let (.numeric,t) ← TypedCallback.Read.family t | none
  return t

def ctor (x : String) := binding x ++ [.word "new",.word "TA",.lp,.word "makeCtorArg",.lp]
def single := ctor "ta" ++ [.decimal 1,.rp,.rp,.semi]
def applyTo (x : String) : Parts := [.word x,.dot,.word "with",.lp]
def compare : Parts := [.word "assert",.dot,.word "compareArray",.lp]
def close : Parts := [.rc,.rp,.semi]

def actual : Reader V := fun t => do
  let (x,t) ← datum t
  if let .text s := x then
    guard (s = ascii "1" ∨ s = ascii "-1" ∨ s = ascii "dog")
  return (.primitive x,t)

def array : Reader Column := fun t => do
  let (xs,t) ← TypedSetGate.Read.literal 11 (← take [.lb] t)
  guard (xs.all fun x => match x with | .number _ => true | _ => false)
  return (xs,t)

def row : Reader Call := fun t => do
  let (i,t) ← actual (← take (compare ++ applyTo "arr") t)
  let (v,t) ← actual (← take [.comma] t)
  let (xs,t) ← array (← take [.rp,.comma] t)
  return (⟨i,v,some xs⟩,← finish t)

def many : Nat → Tokens → Option (List Call)
  | 0,_ => none
  | n+1,t => do
    if let some [] := take close t then return []
    let (c,t) ← row t
    return c :: (← many n t)

def values (t : Tokens) : Option Program := do
  let (xs,t) ← array (← take (ctor "arr") t)
  let calls ← many 9 (← take [.rp,.rp,.semi] t)
  return ⟨.values,.plain,.list xs,calls⟩

def method (x : String) := binding x ++ [.lc,.word "valueOf",.lp,.rp,.lc]
def logger (x : String) : Parts := method x ++ [.word "logs",.dot,.word "push",.lp,.str (ascii x),
  .rp,.semi,.word "return",.decimal 0,.semi,.rc,.rc,.semi]

def order (t : Tokens) : Option Program := do
  let [] ← take (single ++ binding "logs" ++ [.lb,.rb,.semi] ++ logger "index" ++ logger "value" ++
    applyTo "ta" ++ [.word "index",.comma,.word "value",.rp,.semi] ++ compare ++
    [.word "logs",.comma,.lb,.str (ascii "index"),.comma,.str (ascii "value"),.rb,.rp,.semi] ++
    close) t | none
  return ⟨.values,.order,.count 1,[⟨.object 3,.object 4,some [.number .posZero]⟩]⟩

def calls (t : Tokens) : Option Program := do
  let t ← take single (← ordinary t)
  let (i,t) ← actual (← take (binding "result" ++ applyTo "ta") t)
  let (v,t) ← actual (← take [.comma] t)
  let (want,t) ← datum (← take ([.rp,.semi] ++ same ++
    [.word "result",.lb,.decimal 0,.rb,.comma]) t)
  let [] ← take close (← finish t) | none
  return ⟨.calls,.plain,.count 1,[⟨i,v,some [want]⟩]⟩

def thrower (x : String) : Parts := method x ++ [.word "throw",.word "new",.word "MyError",
    .lp,.rp,.semi,.rc,.rc,.semi]

def raiseCall (t : Tokens) : Option Tokens := take (raises "MyError" ++ applyTo "ta") t

def failValue : Reader Call := fun t => do
  let (x,t) ← actual (← raiseCall t)
  let t ← take [.comma,.word "value",.rp,.semi,.rc] t
  return (⟨x,.object 3,none⟩,← finish t)

def rest (t : Tokens) : Option (List Call) := do
  if let some t := take (thrower "index") t then
    let (_,t) ← text (← take (method "value" ++ [.word "throw",.word "new",.word "Test262Error",.lp]) t)
    let t ← raiseCall (← take [.rp,.semi,.rc,.rc,.semi] t)
    let [] ← take ([.word "index",.comma,.word "value",.rp,.semi,.rc,.rp,.semi] ++ close) t | none
    return [⟨.object 3,.object 4,none⟩]
  let (first,t) ← failValue (← take (thrower "value") t)
  let (second,t) ← failValue t
  let [] ← take close t | none
  return [first,second]

def abrupt (t : Tokens) : Option Program := do
  let t ← ordinary (← take [.word "function",.word "MyError",.lp,.rp,.lc,.rc] t)
  return ⟨.calls,.abrupt,.count 1,← rest (← take single t)⟩

end Read

def parse (area : Area) (t : Tokens) : Option Program := do
  match area with
  | .values =>
    let t ← Read.arrow t
    Read.values t <|> Read.order t
  | .calls => Read.calls t <|> Read.abrupt t
end JsProof.Test262.TypedWith
