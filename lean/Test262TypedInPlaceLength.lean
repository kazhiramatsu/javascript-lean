import Test262TypedInPlaceLengthRun

/-!
Whole-script reading, including the zero immediately after return, the explicit
passthrough-only selection and the order of the count and compare assertions.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedInPlaceLength
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrays.Mirror (window upper exchange)
open TypedArrayIndex (Snapshot region successive)
open TypedColumn (Writes Normalized lane)
open ByteConversions (Column atIndex)
open DataViews (Update History Encoding Admits replay)
open TypedSearch (KeyProof)
open TypedSwaps (Row Cells Blank Common Complete Steps)
open TypedArrayFamily (Family Features Factory Visits)
open TypedArrayStates (Layout bufferId targetId target secondId)
open TypedArrayBrands (Entry resolve number)
open TypedSpan (Every every)
open KeyedTable.Read (take word text datum Reader)
open JsProof.Test262.Assignments (ascii)
open TypedCallback (Parts)
open TypedCallback.Read (binding same finish nat family)
open Assign (lengthKey)
open TypedCallbackLength (Shadow installed parent concrete ownBase)
open TypedCallbackLength.Read (namedDescriptor fixedFactory counter proto view)
open TypedArrayIndex (Classified)
open Properties (Applied)
open TypedColumn (ready built witness input normalize)

abbrev Tokens := Lex.Tokens
def lexAll := TypedCallback.lexAll

structure Program where
  family : Family
  xs : Column
  count : Nat
  deriving Repr, Lean.ToExpr

namespace Read

def descriptor (t : Tokens) : Option Tokens := do
  let t ← TypedCallback.Read.increment "getCalls" (← take counter t)
  let (⟨.decimal 0,_,false⟩::t) ← take [.word "return"] t | none
  take ([.semi,.rc,.rc,.semi] ++ namedDescriptor (proto "TypedArray")) t

def values : Nat → Reader Column
  | 0,_ => none
  | n+1,t => do
    let (x,t) ← datum t
    if let some t := take [.rb] t then return ([x],t)
    let (xs,t) ← values n (← take [.comma] t)
    return (x::xs,t)

def create := binding "sample" ++ [.word "new",.word "TA",.lp,.word "makeCtorArg",.lp,.lb]
def install := namedDescriptor (proto "TA") ++ namedDescriptor view

def invoke (a : Area) : Parts :=
  let clear := if a = .sort then [.word "getCalls",.eq,.decimal 0,.semi] else ([] : Parts)
  let result := if a = .sort then binding "result" else []
  clear ++ install ++ result ++ [.word "sample",.dot,.word a.name,.lp,.rp,.semi]

def compare (t : Tokens) : Option Tokens := do
  finish (← take [.word "assert",.lp,.word "compareArray",.lp,.word "result",.comma,
    .word "sample",.rp] t)

end Read

def parse (a : Area) (t : Tokens) : Option Program := do
  let (f,t) ← family (← Read.descriptor t)
  let (xs,t) ← Read.values 10 (← take Read.create t)
  let (calls,t) ← nat (← take ([.rp,.rp,.semi] ++ Read.invoke a ++ same ++
    [.word "getCalls",.comma]) t)
  let t ← finish t
  let t ← if a = .sort then Read.compare t else some t
  let [] ← take fixedFactory t | none
  return ⟨f,xs,calls⟩

def verify (a : Area) (p : Program) :=
  decide (p.count = 0) && (p.family.elements true).all (fun e => accepted p.xs e a)

structure Passed (a : Area) (p : Program) : Prop where
  factory : ∀ flags : Features, flags.direct = [.passthrough]
  observed : p.count = 0
  executions : ∀ flags : Features, ∀ half le,
    Every (fun f => f = .passthrough ∧ Visits (fun e => Installed a e ∧ Done p.xs e le p.count a)
      (p.family.elements half)) flags.direct

theorem verified {area : Area} {p : Program} (ok : verify area p = true) : Passed area p := by
  rw [verify,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨observed,rows⟩ := ok
  refine ⟨Features.only_passthrough,observed,?_⟩
  intro flags half le
  rw [observed,Features.only_passthrough]
  refine ⟨⟨rfl,?_⟩,True.intro⟩
  apply TypedArrayFamily.visits_iff.mpr
  intro e hit
  have member := ((p.family.admitted e half).mp hit).1
  exact ⟨installation _ _,run ((checked_all _ _).mp rows e
    ((p.family.admitted e true).mpr ⟨member,.inl rfl⟩)) flags le⟩

def Pass (area : Area) (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse area ts = some p ∧ Passed area p

theorem passBoth {area : Area} {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse area ts = some p)
    (checked : verify area p = true) (mode : Bool) : Pass area mode (script mode src) :=
  ⟨ts,p,lexedWith lexAll bind comment lex mode,read,verified checked⟩
end JsProof.Test262.TypedInPlaceLength
