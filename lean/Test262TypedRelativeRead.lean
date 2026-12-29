import Test262TypedRelativeSyntax

/-!
Global and inherited method assertions, typed constructor arguments,
the sparse filler branch and the helper mode are read from the source.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedRelative
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text datum Reader)
open Assignments (ascii)
open TypedCallback (Parts)
open TypedCallback.Read (same)

namespace Read

def helper : Parts := [.word "testWithTypedArrayConstructors",.lp]

def method (x : String) : Parts := [.word x,.dot,.word "prototype",.dot,.word "at"]

def callable (x : String) (t : Tokens) : Option Tokens := do
  endAssertion (← take (same ++ [.word "typeof"] ++ method x ++
    [.comma,.str (ascii "function")]) t)

def start (bind : Parts) (t : Tokens) : Option Tokens := do
  let ⟨.word "=>",_,false⟩::t ← take (helper ++ bind) t | none
  take [.lc] t

def borrowed (x : String) (t : Tokens) : Option Tokens := do
  let t ← endRaises (← take (method x ++ [.dot,.word "call",.lp,.word "undefined",.rp]) (← throws t))
  endRaises (← take (method x ++ [.dot,.word "call",.lp,.word "null",.rp]) (← throws t))

def invalid (t : Tokens) : Option Program := do
  let t ← start [.word "TA"] (← borrowed "TypedArray" t)
  let t ← borrowed "TA" (← callable "TA" t)
  let [] ← take [.rc,.comma,.word "null",.comma,.lb,.str (ascii "passthrough"),.rb,.rp,.semi] t | none
  return .invalid

def filler : Parts := [.word "let",.word "filler",.eq,.decimal 0,.semi,.word "if",.lp,.word "TA",
    .dot,.word "name",.dot,.word "startsWith",.lp,.str (ascii "Float"),.rp,.rp,.lc,
    .word "filler",.eq,.word "NaN",.semi,.rc]

def check (bound hole : Bool) : Reader Query := fun t => do
  if let some t := throws t then
    let (x,t) ← atCall bound t
    return (⟨x,.error⟩,← endRaises t)
  let (x,t) ← atCall bound (← take same t)
  let t ← take [.comma] t
  if let some t := take [.word "filler"] t then
    guard hole
    return (⟨x,.filler⟩,← endAssertion t)
  let (want,t) ← value t
  return (⟨x,.known want⟩,← endAssertion t)

def calls (t : Tokens) : Option Program := do
  let t ← start [.lp,.word "TA",.comma,.word "makeCtorArg",.rp] t
  let t := (callable "TA" t).getD t
  let (hook,t) := match Read.hook t with
    | some (x,t) => (some x,t)
    | none => (none,t)
  let (items,t) ← array (← take [.word "let",.word "a",.eq,.word "new",.word "TA",.lp,
      .word "makeCtorArg",.lp] t)
  let t ← take [.rp,.rp,.semi] t
  let (hasFiller,t) := match take filler t with
    | some t => (true,t)
    | none => (false,t)
  let (tests,t) ← series (check hook.isSome hasFiller) t
  let (count,t) ← if let some t := take (same ++ [.word "valueOfCallCount",.comma]) t then do
    guard hook.isSome
    let (n,t) ← small t
    pure (some n,← endAssertion t)
  else some (none,t)
  let [] ← take [.rc,.rp,.semi] t | none
  return .calls ⟨hook,items,tests,count⟩

end Read

def parse (t : Tokens) : Option Program := do
  let t ← Read.callable "TypedArray" t
  Read.calls t <|> Read.invalid t
end JsProof.Test262.TypedRelative
