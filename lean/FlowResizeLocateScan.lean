import FlowResizeLocateDirect
import FlowResizeLocateJoin

/-! A direct typed join rejects an absent length and otherwise uses
the stored view length and comma separator. Relate each entire trace,
including its final heap, to the invocation on the actual witness. -/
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
open TypedRABLocate (expect Joined)
variable {result : Objects.Completion Text}

def scan (r : Region) (s : Buffer) (big : Bool) : Code Memory (Objects.Completion Text) :=
  match r.length s.size with
  | none => .done .typeError
  | some n => Flow.JoinSchedule.scan (joinMethods r s big) ⟨owner,n,[44]⟩ 0 [] n

theorem scan_eq : effect (scan r s big) initial = TypedRABLocate.scan r s big := by
  unfold scan TypedRABLocate.scan
  cases r.length s.size with
  | none => rfl
  | some n =>
    exact Flow.Linear.effect_of_implements
      (Flow.JoinSchedule.scan_iff (formatted r s big) ⟨owner,n,[44]⟩ 0 [] n) initial

theorem scan_iff (image : Image e le s b) :
    Trace (scan r s (format e).big) initial result t ↔
      Trace (Flow.TypedJoining.invoke (joinMethods r s (format e).big) (r.record e b) .undef)
        initial result t := by
  unfold Trace
  rw [Flow.Linear.trace_iff,Flow.Linear.trace_iff,scan_eq,Flow.Linear.effect_of_implements
    (Flow.TypedJoining.invoke_iff (formatted ..) ..),TypedRABLocate.witness image]

def directJoin (r : Region) (s : Buffer) (big : Bool) (expected : Text) (raises : Bool) :
    Code Unit Unit :=
  (isolate initial (scan r s big)).bind fun pair =>
    require (pair.1 = expect raises expected) (.done ())

theorem directJoin_iff (image : Image e le s b) :
    Trace (directJoin r s (format e).big expected raises) () () () ↔
      Joined r s e b expected raises := by
  rw [Trace,Flow.VM.execution_iff,directJoin,Runs.bind_iff]
  constructor
  · rintro ⟨⟨out,t⟩,⟨⟩,call,done⟩
    have hit : out = expect raises expected := (Flow.Linear.require_iff.mp done).1
    cases hit
    have actual := Flow.VM.execution_iff.mpr (Flow.Linear.isolate_iff.mp call).1
    exact ⟨t,(Flow.TypedJoining.trace (formatted ..)).mp ((scan_iff image).mp actual)⟩
  · rintro ⟨t,ran⟩
    have actual := (scan_iff image).mpr ((Flow.TypedJoining.trace (formatted ..)).mpr ran)
    exact ⟨(expect raises expected,t),(),
      Flow.Linear.isolate_iff.mpr ⟨Flow.VM.execution_iff.mp actual,rfl⟩,
      Flow.Linear.require_iff.mpr ⟨rfl,.done⟩⟩

end JsProof.Test262.ResizeLocate
