import FlowResizeLocateDispatch
import FlowTypedRABSequenceBatch

/-! The logical dispatch and byte-level validation refer to the same
receiver, visible length, expected completion, and stored elements. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ResizeLocate
open IteratorResizeCallback (Memory initial concrete emitted cells)
open IteratorResize (Buffer Region Image owner)
open IteratorRegrow (Views)
open IteratorLocate (plan ops Call)
open Flow.Linear (Code machine effect require fetch isolate)
open Flow (Runs)
open Flow.Effect (Implements)
open Objects.Assign (lengthKey indexKey)
open Objects.TypedArrays (Element)
open Objects.Resizable (Block)
open Objects.ArraySearch (Offset truncate Method)
open Values (Number Datum Text)
open GeneratorMeta (V)
open TypedArrayResize (format)
open DataViewFlow (Trace)
variable {e : Element} {le big raises : Bool} {r : Region} {b : Block} {s : Buffer}
  {vs : Views} {h t : Memory} {v : V} {val : Datum} {m : Method}
  {needle : Option Nat} {off : Option Number} {expected : Text}
open TypedRABLocate (expect Query Inspected)
open ResizeStable (validate validate_iff)
variable {q : Query}

def Checked (vs : Views) (e : Element) (le : Bool) (s : Buffer) (b : Block) (q : Query) :=
  let r := vs.get q.raw.view
  let w := r.record e b
  Image e le s b ∧ Available r s e le b ∧ ResizeAt.Helpers e ∧
    w.length = r.length s.size ∧ Trace (validate w) () (expect q.raises w) () ∧
    Trace (dispatch r s e q.raises q.raw.call) () () () ∧ LinkedCall r e b q.raw.call

theorem checked_iff : Checked vs e le s b q ↔ Inspected vs e le s b q := by
  constructor
  · rintro ⟨image,access,helper,length,valid,ran⟩
    obtain ⟨lookup,result⟩ := (dispatch_iff image access).mp ran
    exact ⟨image,available_iff.mp access,ResizeAt.helpers_iff.mp helper,lookup,length,
      validate_iff.mp valid,result⟩
  · intro ok
    have access := available_iff.mpr ok.access
    exact ⟨ok.stored,access,ResizeAt.helpers_iff.mpr ok.helperValue,ok.length,
      validate_iff.mpr ok.validation,(dispatch_iff ok.stored access).mpr ⟨ok.dispatch,ok.result⟩⟩

def directLens (vs : Views) : ResizeSequence.Lens (TypedRABLocate.engine vs) where
  code e s q := dispatch (vs.get q.raw.view) s e q.raises q.raw.call
  inspect := Checked vs
  realizes := checked_iff
  runs _ ok := ok.2.2.2.2.2.1

end JsProof.Test262.ResizeLocate
