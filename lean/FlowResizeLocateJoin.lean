import FlowResizeLocateAccess
import FlowTypedJoinRun

/-! Render only the entries read in sequence. The returned text
determines the original join evidence, including the list of picks. -/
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
open IteratorLocate (formatOps render Joined)

def joinMethods (r : Region) (s : Buffer) (big : Bool) :
    Flow.JoinSchedule.Methods IteratorResizeCallback.State Empty Empty :=
  ⟨methods r s big,fun x => fetch (render x) fun str => .done (.normal str)⟩

theorem formatted (r : Region) (s : Buffer) (big : Bool) :
    Flow.JoinSchedule.Models machine (joinMethods r s big) (formatOps r s big) := by
  refine ⟨methods_iff ..,?_⟩
  intro v h out t
  rw [Flow.Linear.runs_iff]
  unfold joinMethods formatOps
  dsimp only
  cases render v <;> exact Iff.rfl

def join (r : Region) (s : Buffer) (big : Bool) (expected : Text) : Code Unit Unit :=
  let cmd := Flow.JoinSchedule.invoke (joinMethods r s big) (.object owner) .undef 8
  (isolate initial cmd).bind fun pair => require (pair.1 = .normal expected) (.done ())

theorem join_iff (small : s.size ≤ 8) :
    Trace (join r s big expected) () () () ↔ Joined r s big expected := by
  rw [Trace,Flow.VM.execution_iff,join]
  dsimp only
  rw [Runs.bind_iff]
  constructor
  · rintro ⟨⟨out,t⟩,⟨⟩,call,done⟩
    have accepted : out = .normal expected := (Flow.Linear.require_iff.mp done).1
    cases accepted
    have actual := Flow.VM.execution_iff.mpr (Flow.Linear.isolate_iff.mp call).1
    obtain ⟨cost,ran,_⟩ := (Flow.JoinSchedule.trace (formatted ..)).mp actual
    obtain ⟨p,u,parts,prep,reads,count,eq,text⟩ := Objects.ArrayJoin.normal_result ran
    rw [IteratorLocate.length_held _ small] at prep
    cases prep
    rw [eq] at ran
    exact ⟨_,_,ran,reads,count,text⟩
  · intro ok
    obtain ⟨t,parts,ran,_⟩ := ok.execution
    have actual := (Flow.JoinSchedule.trace (formatted ..)).mpr
      ⟨_,ran,Nat.le_trans (IteratorLocate.bound r s) small⟩
    exact ⟨(.normal expected,t),(),Flow.Linear.isolate_iff.mpr ⟨Flow.VM.execution_iff.mp actual,rfl⟩,
      Flow.Linear.require_iff.mpr ⟨rfl,.done⟩⟩

end JsProof.Test262.ResizeLocate
