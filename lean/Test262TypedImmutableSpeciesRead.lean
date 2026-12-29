import Test262TypedImmutableSpeciesSyntax

/-!
Only filter with !index, map with value + value, and a full-length
slice with numeric conversion hooks are in scope. Read the expected
event list literally and compare it with the operational trace later.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedImmutableSpecies
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrays.Immutable (Access)
open TypedArrayFamily (Family Features Factory Visits)
open ByteConversions (Column atIndex)
open KeyedTable.Read (take datum text word Reader)
open TypedCallback.Read (binding raises finish)
open Assignments (ascii)

namespace Read
open TypedImmutableGate.Read (head dense compare)

def coerce (name : String) (n : Nat) (t : Tokens) : Option Tokens := do
  let t ← take [.lc,.word "valueOf",.lp,.rp,.lc] (← take (binding name) t)
  let t ← push (name ++ ".valueOf") t
  take [.word "return",.decimal n,.semi,.rc,.rc,.semi] t

def call (t : Tokens) : Option Tokens := do
  take [.word "ta",.dot] (← take (raises "TypeError") t)

def callback (t : Tokens) : Option Tokens := do
  let t ← take [.lp,.word "function",.lp,.word "value",.comma,.word "index",.rp,.lc] t
  take [.word "calls",.dot,.word "push",.lp] t

def body (keep : Bool) (t : Tokens) : Option Tokens := do
  let label := if keep then "filter index " else "map index "
  let t ← take [.str (ascii label),.plus,.word "index",.rp,.semi,.word "return"] t
  let t ← if keep then take [.bang,.word "index"] t
    else take [.word "value",.plus,.word "value"] t
  take [.semi,.rc] t

def method : Reader Method := fun t => do
  if let some t := coerce "start" 0 t then
    let t ← call (← coerce "end" 2 t)
    return (.slice,← take [.word "slice",.lp,.word "start",.comma,.word "end"] t)
  let t ← call t
  if let some t := take [.word "filter"] t then
    return (.filter,← body true (← callback t))
  return (.map,← body false (← callback (← take [.word "map"] t)))

def expected : Reader Column := fun t => do
  let t ← finish (← take [.rp,.semi,.rc] t)
  let (xs,t) ← dense (← take (binding "expectCalls") t)
  let t ← compare (← take [.semi] t)
  return (xs,← finish (← take [.word "calls",.comma,.word "expectCalls"] t))

end Read

def parse (t : Tokens) : Option Program := do
  let ((xs,ys),t) ← Read.prepare (← TypedImmutableGate.Read.head t)
  let (op,t) ← Read.method t
  let (events,t) ← Read.expected t
  let [] ← take [.rc,.rp,.semi] t | none
  return ⟨op,xs,ys,events⟩
end JsProof.Test262.TypedImmutableSpecies
