import Test262StringBoundSplitResult

/-! The callback-free observation sequence reads the same global
binding at every use. The substring call operates on the result of
a fresh indexed Get, with the actual primitive as receiver. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 23000
set_option maxHeartbeats 2300000
namespace JsProof.Test262.StringBoundSplit
open StringBoundGlobal
open Objects
open Values (Text Datum)
open StringScripts (World State getter proto)
open RegExpIterator (globalId functionPrototype)
open PrimitiveHome (key)
open RegExpMatch (Lookup Resolved resolved)
open BoxedBrand (link)

open StringSplitOrder (Methods)

def observe (h : World) (p : Program) (j : ObjectId) : Bool :=
  checkType j p.expected.typeName && RegExpMatch.resolve h (reads p j) &&
    match StringMutation.read h j (Assign.indexKey p.expected.index) with
    | some (.primitive (.text s),t) => substring s p.expected t
    | _ => false

def Observed (h : World) (p : Program) (j : ObjectId) :=
  (∀ calls : IntrinsicType.Callability, calls j = false →
    IntrinsicType.typeOf calls (.object j) = text p.expected.typeName) ∧
    Resolved h (reads p j) ∧
    ∃ s t, Get getter h j (Assign.indexKey p.expected.index) (.object j) 3 (.normal (text s),t) ∧
      Substring s p.expected t

theorem observed (ok : observe h p j = true) : Observed h p j := by
  rw [observe,Bool.and_eq_true,Bool.and_eq_true] at ok
  obtain ⟨⟨kind,fields⟩,index⟩ := ok
  refine ⟨typed kind,resolved fields,?_⟩
  split at index
  next s t read => exact ⟨s,t,StringMutation.read_iff.mp read,substring_ok index⟩
  next => cases index

end JsProof.Test262.StringBoundSplit
