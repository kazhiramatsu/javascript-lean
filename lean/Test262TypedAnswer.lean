import Test262TypedAnswerRead

/-!
Two reductions with independent counters and initial accumulator cases,
and two forEach calls, are scoped separately. The result is checked
after the whole traversal rather than the first callback return.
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

def each (arg result : String) : Reader Batch := fun t => do
  let (x,t) ← sample arg t
  let t ← take (binding result ++ [.word arg,.dot,.word "forEach",.lp] ++ block) t
  let (v,t) ← datum (← ret t)
  let (expected,t) ← assertValue result (← take [.semi,.rc,.rp,.semi] t)
  return (⟨x,[⟨.forEach,.fixed (.primitive v),expected,none,none⟩]⟩,t)

def both (ts : Tokens) : Option (List Batch) := do
  let (x,t) ← each "sample1" "result1" ts
  let (y,t) ← each "sample2" "result2" t
  let [] ← take endAll t | none
  return [x,y]

def fold (extra : Bool) : Reader Batch := fun t => do
  let (x,t) ← seed (← take [.word "calls",.eq,.decimal 0,.semi,.word "result",.eq] t)
  let (m,t) ← method t
  guard m.folds
  let t ← TypedCallback.Read.increment "calls" (← take block t)
  let ⟨.equal false false,_,_⟩::t ← take [.word "if",.lp,.word "calls"] t | none
  let (n,t) ← TypedCallback.Read.nat t
  let (v,t) ← datum (← ret (← take [.rp,.lc] t))
  let t ← take [.semi,.rc,.rc] t
  let t ← (if extra then take [.comma,.decimal 0] t else some t)
  let (expected,t) ← assertValue "result" (← take [.rp,.semi] t)
  let arg : Option V := if extra then some (num 0) else none
  return (⟨x,[⟨m,.count n (.primitive v) .undef,expected,none,arg⟩]⟩,t)

def reductions (ts : Tokens) : Option (List Batch) := do
  let (x,t) ← fold false (← take [.word "var",.word "calls",.comma,.word "result",.semi] ts)
  let (y,t) ← fold true t
  let [] ← take endAll t | none
  return [x,y]

end Read

def parse (ts : Tokens) : Option Program := do
  let (f,t) ← family ts
  if let some b := Read.find t then return ⟨f,[b]⟩
  if let some tasks := Read.both t then return ⟨f,tasks⟩
  return ⟨f,← Read.reductions t⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Passed p

theorem passBoth {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex mode,read,verified checked⟩
end JsProof.Test262.TypedAnswer
