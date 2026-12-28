import Test262TypedSetPrimitiveCast

/-!
Closed lists of fresh local receivers, primitive sources and explicit
checks on either all cells or a nullish-source TypeError. Symbol descriptions
are strings, and symbol identity never escapes its one projected call.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSetPrimitive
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

open TypedSetGate (Origin Claim Call sample secondary layout isBig Lookup lookup)
open TypedArraySetup (Request Detached)
open TypedArrays.Transfer (branded inspect inspect_iff)
open TypedArrays (Capacity Slots Observe)
open TypedSetStore (Edit Edits image Hooks Concrete Representative)
open TypedStaticStore (record)
open TypedSetGate (isBig)
open TypedSetGate.Read (create literal endOf)

abbrev Tokens := Lex.Tokens
def lexAll := TypedCallback.lexAll

inductive Result where
  | cells (values : Column)
  | typeError
  deriving Repr, Lean.ToExpr, DecidableEq

structure Task where
  before : Column
  source : V
  offset : V
  expected : Result
  deriving Repr, Lean.ToExpr

structure Program where
  k : Family
  tasks : List Task
  deriving Repr, Lean.ToExpr

namespace Read

def input : Reader V := fun t => do
  if let some t := take [.word "Symbol",.lp] t then
    let desc := text t
    return (.symbol TypedSetGate.Id.symbol,← take [.rp] ((desc.map Prod.snd).getD t))
  let (x,t) ← datum t
  return (.primitive x,t)

def setter (id : String) : Reader (V × V) := fun t => do
  let (x,t) ← input (← take [.word id,.dot,.word "set",.lp] t)
  let (v,t) ← TypedSetGate.Read.offset .bare t
  return ((x,v),← take [.rp,.semi] t)

def compared (id : String) : Reader Column := fun t => do
  let t ← take [.word "assert",.dot,.word "compareArray",.lp,.word id,.comma,.lb] t
  let (xs,t) ← literal 11 t
  return (xs,← finish t)

def localName (seen : List String) : Reader String := fun t => do
  let (id,t) ← word (← take [.word "var"] t)
  guard (["t","ta1","ta2","ta3","ta4","ta5","ta6","ta7"].contains id && !seen.contains id)
  return (id,t)

def tasks (k : Family) : Nat → List String → Tokens → Option (List Task)
  | 0,_,_ => none
  | n+1,seen,t => do
    if let some [] := take endOf t then return []
    let (id,t) ← localName seen t
    let (xs,t) ← TypedCallback.Read.create k (← take [.eq] t)
    guard (xs.length ≤ 10)
    let t ← take [.semi] t
    let check := take (raises "TypeError") t
    let ((x,v),t) ← setter id (check.getD t)
    let claim := if check.isSome then
      (take [.rc] t).bind finish |>.map (Result.typeError,·)
    else (compared id t).map fun (xs,t) => (.cells xs,t)
    let (expected,t) ← claim
    return ⟨xs,x,v,expected⟩::(← tasks k n (id::seen) t)

end Read

def parse (t : Tokens) : Option Program := do
  let (k,t) ← TypedCallback.Read.family t
  return ⟨k,← Read.tasks k 8 [] t⟩
end JsProof.Test262.TypedSetPrimitive
