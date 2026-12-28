import Test262ArraySizeSyntax

/-!
Construction from the other realm and current-realm length
definition are disjoint profiles. An explicit lock must be evaluated
before the last assertion, exactly once.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArraySize
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take text datum word number Reader)
open IteratorCopy.Read (endAssertion endObject)
open Assign (lengthKey)
open Arrays
open Arrays.SetLength (Request Invoked Evaluated Applied)
open Objects.Properties (Fields)
open Assignments (ascii)

namespace Read

def define (owner : String) : Parts := [.word owner,.dot,.word "defineProperty",.lp]

def attr (owner : String) (locked : Bool) : Reader Shape := fun t => do
  let receiver := if locked then [KeyedTable.Read.Atom.word "array"] else [.lb,.rb]
  let t ← named (← take (define owner ++ receiver ++ [.comma]) t)
  let (d,t) ← shape (← take [.comma] t)
  return (d,← take [.rp] t)

def checked (locked : Bool) : Reader Attempt := fun t => do
  if let some (kind,t) := throws t then
    let (fields,t) ← attr "Object" locked t
    return (⟨locked,fields,kind⟩,← endAssertion (← take [.semi,.rc] t))
  let (fields,t) ← attr "Reflect" locked (← take [.word "assert",.lp,.bang] t)
  return (⟨locked,fields,.refused⟩,← endAssertion t)

def calls : Nat → Tokens → Option (List Attempt)
  | 0,_ => none
  | _+1,[] => some []
  | n+1,t => do
    if let some t := take [.word "var",.word "array",.eq,.lb,.rb,.semi] t then
      let (.writable false,t) ← attr "Object" true t | none
      let (a,[]) ← checked true (← take [.semi] t) | none
      return [a]
    let (a,t) ← checked false t
    return a :: (← calls n t)

def foreign : Tokens → Option Program := fun t => do
  let t ← take [.word "var",.word "OArray",.eq,.word "$262",.dot,.word "createRealm",.lp,
    .rp,.dot,.word "global",.dot,.word "Array",.semi,.word "var",.word "array",.eq,
    .word "new",.word "OArray",.lp,.rp,.semi] t
  let (expected,t) ← throws t
  let (n,t) ← number (← take [.word "array",.dot,.word "length",.eq] t)
  let [] ← endAssertion (← take [.semi,.rc] t) | none
  return .otherRealm n expected

end Read

def parse (t : Tokens) : Option Program := do
  if let some p := Read.foreign t then return p
  let cases ← Read.calls 15 t
  guard (!cases.isEmpty)
  return .localCalls cases
end JsProof.Test262.ArraySize
