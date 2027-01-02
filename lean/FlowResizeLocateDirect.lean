import FlowResizeLocateAccess
import FlowTypedSearchInvoke
import Test262TypedRABLocateStage

/-! The typed search checks for an absent or empty witness length
before conversion of the start position. Reachable scan windows use
exactly the visible slots exposed by the physical view. -/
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
open TypedRABLocate (input backing expect Searched)
open TypedSearchComposition (invoke)

def start (off : Option Number) : TypedSearchComposition.OffsetPlan Unit :=
  .done (.normal (off.map truncate))

def directSearch (r : Region) (s : Buffer) (big : Bool) (m : Method) (needle : Option Nat)
    (off : Option Number) (val : Datum) (raises : Bool) : Code Unit Unit :=
  (invoke (backing r s big) (input r s big m needle off) (start off)).bind fun out =>
    require (out = expect raises (.primitive val)) (.done ())

theorem directSearch_iff (image : Image e le s b) (access : Available r s e le b) :
    Trace (directSearch r s (format e).big m needle off val raises) () () () ↔
      Searched r s (format e).big m needle off val raises := by
  have snap := TypedSearchComposition.snapshots_iff.mpr
    (TypedRABLocate.faithful image (available_iff.mp access) m needle off)
  have law := TypedSearchComposition.invoke_iff (p:=input r s (format e).big m needle off)
    (d:=backing r s (format e).big) (s:=()) (u:=()) (index:=start off)
    (ans:=expect raises (.primitive val)) rfl
  rw [Trace,Flow.VM.execution_iff,directSearch,Runs.bind_iff]
  constructor
  · rintro ⟨out,⟨⟩,ran,ok⟩
    cases (Flow.Linear.require_iff.mp ok).1
    exact law.mp ⟨snap,Flow.VM.execution_iff.mpr ran⟩
  · intro ok
    exact ⟨_,(),Flow.VM.execution_iff.mp (law.mpr ok).2,
      Flow.Linear.require_iff.mpr ⟨rfl,.done⟩⟩

end JsProof.Test262.ResizeLocate
