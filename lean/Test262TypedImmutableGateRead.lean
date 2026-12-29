import Test262TypedImmutableGateSyntax

/-!
Require a captured TypeError, no recorded coercion, and comparison
with a fresh reference typed array. The comparator path exercises
a second empty immutable buffer.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedImmutableGate
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrays.Immutable (Access Method)
open TypedArrayFamily (Family Features Factory Visits)
open ByteConversions (Column atIndex)
open KeyedTable.Read (take datum text word Reader)
open TypedCallback.Read (binding raises finish)
open Assignments (ascii)

namespace Read

def selection (op : Method) : TypedCallback.Parts :=
  match op with
  | .copyWithin => [.word "copyWithin",.lp,.word "target",.comma,.word "start",.comma,.word "end"]
  | .fill => [.word "fill",.lp,.word "value",.comma,.word "start",.comma,.word "end"]
  | .set => [.word "set",.lp,.word "source",.comma,.word "offset"]
  | .sort _ => [.word "sort",.lp,.word "comparator"]
  | .reverse => [.word "reverse",.lp]

def capture (receiver : String) (op : Method) (t : Tokens) : Option Tokens := do
  let t ← take [.word receiver,.dot] (← take (raises "TypeError") t)
  let t ← take (selection op) t
  finish (← take [.rp,.semi,.rc] t)

def emptySort (t : Tokens) : Option Tokens := do
  let t ← take [.word "calls",.eq,.lb,.rb,.semi] t
  let t ← take [.word "new",.word "TA",.lp,.word "makeCtorArg",.lp,.decimal 0,.rp,.rp,.semi]
    (← take (binding "empty") t)
  capture "empty" (.sort true) t

def silence (t : Tokens) : Option Tokens := do
  finish (← take [.word "calls",.comma,.lb,.rb] (← compare t))

def body : Reader Program := fun t => do
  let (logged,t) := match take [.word "var",.word "calls",.eq,.lb,.rb,.semi] t with
    | some rest => (true,rest)
    | none => (false,t)
  let (xs,t) ← construct (← take (binding "ta") t)
  let (op,t) ← if logged then effects t else some (.reverse,t)
  let t ← capture "ta" op t
  let (expected,t) ← unchanged (← if logged then silence t else some t)
  let t ← if op = .sort true then emptySort t else some t
  return (⟨op,xs,expected⟩,t)

end Read

def parse (t : Tokens) : Option Program := do
  let (p,t) ← Read.body (← Read.head t)
  let [] ← Read.onlyImmutable t | none
  return p
end JsProof.Test262.TypedImmutableGate
