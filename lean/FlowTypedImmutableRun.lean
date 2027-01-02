import FlowTypedImmutableFreeze
import FlowTypedImmutableConvert
import FlowTypedImmutableObserve
import FlowTypedImmutableRepresent

/-! The two checks run against the same transferred block. The
second reads the residual heap of the first. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ImmutableProbe
open Objects.TypedArrays.Immutable (Protection)
open Objects (Descriptor Heap Key)
open Values (Number Datum)
open TypedArrayIndex (Snapshot locate route)
open Flow.Linear (Code fetch)
open Flow.Linear.Query (eval)
open DataViewFlow (Trace)
variable {S : Type} {a : Snapshot} {k : Key} {h : Heap S} {lock : Protection}
  {n : Number} {d : Option Descriptor} {i : Nat}
open Objects (Calls)
open Objects.TypedArrays (Element)
open Objects.TypedArrays.Immutable (World)
open Objects.Assign (indexKey)
open TypedArrayWrite (fromHeap fromView)
open TypedImmutableDescriptor (Flags Probe Written Smaller view)
open ForOf.Resize (scalar)
variable {f : Flags} {x y : Datum} {e : Element} {le : Bool} {w : World}
  {p : TypedImmutableDescriptor.Program}
open TypedArrayOrdinary (State Store)
open ImmutableTrial (convert ValuesOf values_iff Moved moved_iff freeze)
open Flow (Runs)
open TypedImmutableDescriptor (Cell)

def Trial (p : TypedImmutableDescriptor.Program) (le : Bool) (e : Element) :=
  ValuesOf e p.arguments (p.cells e) ∧
  ∃ w, Moved e le (p.cells e) w ∧ Written p.left e ∧ Written p.right e ∧
    Exam w.locked (view w e 2 le) 0 (scalar e p.left.number) (scalar e (p.left.number-1)) p.left.flags ∧
    Exam w.locked (view w e 2 le) 1 (scalar e p.right.number) (scalar e (p.right.number-1)) p.right.flags

theorem trial_iff : Trial p le e ↔ TypedImmutableDescriptor.Ran p le e :=
  ⟨fun ⟨c,w,m,u,v,a,b⟩ => ⟨values_iff.mp c,w,moved_iff.mp m,u,v,exam_iff.mp a,exam_iff.mp b⟩,
   fun ⟨c,w,m,u,v,a,b⟩ => ⟨values_iff.mpr c,w,moved_iff.mpr m,u,v,exam_iff.mpr a,exam_iff.mpr b⟩⟩

def expected (e : Element) (c : Cell) (i : Nat) (h : Store) : Result :=
  let obj := Objects.Value.primitive (scalar e c.number)
  (some (c.flags.data obj),.normal obj,.normal false,.normal obj,indexKey i,false,h)

def inspect (p : TypedImmutableDescriptor.Program) (le : Bool) (e : Element)
    (hook : TypedArrayWrite.Primitive State) (call : Calls State) (h : Store) : Code Unit (Result × Result) :=
  (convert e p.arguments).bind fun xs =>
    (freeze e le xs).bind fun t =>
      let a := view t e 2 le
      (examine t.locked a 0 (scalar e (p.left.number-1)) hook call h).bind fun lhs =>
      (examine t.locked a 1 (scalar e (p.right.number-1)) hook call lhs.2.2.2.2.2.2).bind fun rhs =>
      .done (lhs,rhs)

theorem observed (ok : Trial p le e) (hook : TypedArrayWrite.Primitive State)
    (call : Calls State) (h : Store) :
    Trace (inspect p le e hook call h) () (expected e p.left 0 h,expected e p.right 1 h) () := by
  obtain ⟨converted,w,ready,_,_,a,b⟩ := ok
  obtain ⟨t,ran,_,lock,same⟩ := ImmutableTrial.frozen ready
  have lhs := preserved (transfer_exam same lock a) hook call h
  have rhs := preserved (transfer_exam same lock b) hook call h
  exact Flow.VM.execution_iff.mpr <| Runs.bind_iff.mpr
    ⟨_,_,Flow.VM.execution_iff.mp converted.1,
    Runs.bind_iff.mpr ⟨_,_,Flow.VM.execution_iff.mp ran,
    Runs.bind_iff.mpr ⟨_,_,Flow.VM.execution_iff.mp lhs,
    Runs.bind_iff.mpr ⟨_,_,Flow.VM.execution_iff.mp rhs,.done⟩⟩⟩⟩

end JsProof.Test262.ImmutableProbe
