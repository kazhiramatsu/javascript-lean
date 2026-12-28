import Test262ArrayAlphabetSyntax

/-!
The source may compare a proper prefix and optionally perform two
short-circuited global isNaN checks. A borrowed sort additionally
asserts the ordinary Object tag on the receiver.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayAlphabet
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text number Reader)
open IteratorCells (State Memory plain literal Elements)
open IteratorCells.Read (binding value array)
open IteratorCells.Id (root source control expected repeated arrayCtor arrayProto global)
open Assign (lengthKey indexKey)
open ArrayThis.Read (returned bool endLine)
open ArrayPrepare.Read (small raises endRaises)
open Iteration
open IteratorCopy.Read (endAssertion)
open IteratorBuild.Read (same)
open ArrayThis (checkedField checked_get methodId variableSlot)
open ArrayPrepare (functionProto callId rangeProto freshError exception)
open ArrayEdge (pushId push)
open IteratorMutate (setValue assigned)
open Assignments (ascii)

open ArraySort (SortKey Keyer)
open ArrayFlat (Reply Reads)

namespace Read

def errorEnd (t : Tokens) : Option Tokens := do
  let t ← ArrayCopy.Read.noThrowLine t
  let (_,t) ← text (← take [.word "new",.word "Test262Error",.lp] t)
  take [.rp,.semi,.rc] t

def checkClass (t : Tokens) : Option Tokens := do
  let t ← take [.word "alphabetR",.dot,.word "getClass",.eq,.word "Object",.dot,
    .word "prototype",.dot,.word "toString",.semi,.word "if",.lp,.word "alphabetR",
    .dot,.word "getClass",.lp,.rp,.word "!==",.str (ascii "[object "),.plus,
    .str (ascii "Object"),.plus,.str (ascii "]"),.rp,.lc] t
  errorEnd t

def startLoop : Reader Nat := fun t => do
  let (n,t) ← small (← take (binding "result" ++ [.word "true",.semi,.word "for",.lp] ++
    binding "i" ++ [.decimal 0,.semi,.word "i",.word "<"]) t)
  guard (n ≤ 42)
  let ⟨.word "++",_,false⟩::t ← take [.semi,.word "i"] t | none
  return (n,← take [.rp,.lc] t)

def index (name : String) : Parts := [.word name,.lb,.word "i",.rb]

def skipNaN : Reader Bool := fun t => do
  let some t := take [.word "if",.lp,.bang,.lp,.word "isNaN",.lp] t | return (false,t)
  let ⟨.logical .andOp,_,_⟩::t ← take (index "alphabetR" ++ [.rp]) t | none
  return (true,← take ([.word "isNaN",.lp] ++ index "alphabet" ++ [.rp,.rp,.rp,.lc]) t)

def loop (t : Tokens) : Option (Nat × Bool) := do
  let (n,t) ← startLoop t
  let (skip,t) ← skipNaN t
  let t ← take ([.word "if",.lp] ++ index "alphabetR" ++ [.word "!=="] ++
    index "alphabet" ++ [.rp,.word "result",.eq,.word "false",.semi]) t
  let t ← if skip then take [.rc] t else some t
  let t ← take [.rc,.word "if",.lp,.word "result",.word "!==",.word "true",.rp,.lc] t
  let [] ← errorEnd t | none
  return (n,skip)

end Read

open Read

def parse (t : Tokens) : Option Program := do
  let (obj,t) ← extra t
  let ((left,recSize),t) ← first obj.isSome t
  let t ← take (binding "alphabet" ++ [.lb]) t
  let (right,t) ← items obj.isSome false 0 42 t
  let (desc,t) ← comparison (← take [.semi] t)
  let (name,t) ← word t
  guard (name = "alphabetR" ∨ (name = "alphabet" ∧ recSize = none))
  let args := if desc then [.word "myComparefn"] else []
  let t ← take ([.dot,.word "sort",.lp] ++ args ++ [.rp,.semi]) t
  let t ← if recSize.isSome then checkClass t else some t
  let (count,skip) ← loop t
  return ⟨obj,recSize,left,right,name=="alphabetR",desc,count,skip⟩
end JsProof.Test262.ArrayAlphabet
