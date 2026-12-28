import Test262TypedSetCopyPayload

/-!
A floating helper constructs a source from a dense number column or
the pinned NaNs array. The harness has nine numeric entries. Only
their count is needed because all source bit patterns are quantified.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSetPayload
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArraySetup (factories)
open TypedArrayStates (Layout targetId target bufferId)
open ByteConversions (Column atIndex)
open DataViews (History Admits Update Encoding replay)
open TypedArrayIndex (Snapshot region successive)
open TypedColumn (Writes Normalized normalize lane)
open TypedStaticStore (record Valid)
open TypedArrays.Transfer (Present Runs Copied remote rawOps rawCopy)
open TypedArrays (View Capacity Slots Observe)
open TypedSetGate.Id (typedSrc)
open TypedSetGate (secondary)
open DataViews (Bytes)
open TypedArraySetup (Request)
open KeyedTable.Read (take word text datum Reader)
open TypedCallback (Parts)
open TypedCallback.Read (binding raises simple same finish nat increment)
open Assignments (ascii)
open TypedArrayFamily (floats)
open TypedSetCopy (Payload)
abbrev Tokens := Lex.Tokens
def lexAll := TypedCallback.lexAll

inductive Input where
  | helper
  | literal (values : Column)
  deriving Repr, Lean.ToExpr

def Input.size : Input → Nat
  | .helper => 9
  | .literal xs => xs.length

structure Program where
  source : Input
  count : Nat
  deriving Repr, Lean.ToExpr

namespace Read

def numbers : Reader Input := fun t => do
  if let some t := take [.word "NaNs"] t then return (.helper,t)
  let (xs,t) ← TypedSetGate.Read.literal 11 (← take [.lb] t)
  guard (xs.all fun x => match x with | .number _ => true | _ => false)
  return (.literal xs,t)

def count (xs : Input) : Reader Nat := fun t => do
  if let some t := take [.word "NaNs",.dot,.word "length"] t then
    let .helper := xs | none
    return (9,t)
  nat t

def inspect (n view : String) : Parts := [.word n,.eq,.word "new",.word "Uint8Array",.lp,
  .word view,.dot,.word "buffer",.rp,.semi]

def compare : Parts := [.word "assert",.lp,.word "compareArray",.lp,.word "sourceBytes",.comma,
  .word "targetBytes",.rp,.rp]

def ending : Parts := [.rc,.comma,.word "floatArrayConstructors",.comma,.word "null",.comma,.lb,
  .str (ascii "immutable"),.rb,.rp,.semi]

end Read

def parse (t : Tokens) : Option Program := do
  let t ← take [.word "testWithTypedArrayConstructors",.lp,.word "function"] t
  let t := (take [.word "body"] t).getD t
  let t ← take ([.lp,.word "FA",.comma,.word "makeCtorArg",.rp,.lc] ++ binding "source" ++
    [.word "new",.word "FA",.lp,.word "makeCtorArg",.lp]) t
  let (xs,t) ← Read.numbers t
  let t ← take ([.rp,.rp,.semi] ++ binding "target" ++ [.word "new",.word "FA",.lp]) t
  let (n,t) ← Read.count xs t
  let t ← take ([.rp,.semi,.word "var",.word "sourceBytes",.comma,.word "targetBytes",.semi,
    .word "target",.dot,.word "set",.lp,.word "source",.rp,.semi] ++
    Read.inspect "sourceBytes" "source" ++ Read.inspect "targetBytes" "target" ++ Read.compare) t
  let some [] := take Read.ending ((take [.semi] t).getD t) | none
  return ⟨xs,n⟩

def verify (p : Program) := decide (p.source.size = p.count ∧ p.count ≤ 4096)

inductive All (n : Nat) (half : Bool) : List Factory → Prop where
  | done : All n half []
  | next : Visits (fun e => Payload n e f) (floats half) →
      All n half fs → All n half (f::fs)

structure Passed (p : Program) : Prop where
  matching : p.source.size = p.count
  complete : ∀ flags : Features, ∀ half, All p.count half (factories .mutable flags)

theorem verified {p : Program} (ok : verify p = true) : Passed p := by
  obtain ⟨matched,small⟩ := of_decide_eq_true ok
  refine ⟨matched,fun flags half => ?_⟩
  have all : ∀ fs : List Factory, (∀ f ∈ fs, f ∈ factories .mutable flags) →
      All p.count half fs := by
    intro fs allowed
    induction fs with
    | nil => exact .done
    | cons f fs ih =>
      refine .next (TypedArrayFamily.visits_iff.mpr ?_) (ih fun g hit => allowed g (.tail _ hit))
      exact fun e _ => TypedSetCopy.payload small e (allowed f (.head _))
  exact all _ (fun _ hit => hit)

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex mode,read,verified checked⟩
end JsProof.Test262.TypedSetPayload
