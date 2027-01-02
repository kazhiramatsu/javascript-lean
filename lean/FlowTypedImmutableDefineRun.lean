import FlowTypedImmutableBatch
import FlowTypedImmutableSame
import FlowTypedImmutableFreeze
import FlowTypedImmutableConvert

/-! Reuse the physical byte writer and transfer its pointwise memory
agreement to every command of the complete descriptor test. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ImmutableDefineFlow
open Objects.TypedArrays.Immutable (Protection)
open Objects (Descriptor Heap Key)
open Values (Number Datum)
open TypedArrayIndex (Snapshot locate route)
open Flow.Linear (Code fetch effect)
open Flow.Linear.Query (eval)
open DataViewFlow (Trace)
variable {S : Type} {a : Snapshot} {k : Key} {h : Heap S} {lock : Protection}
  {n : Number} {i : Nat}
open Objects.Properties (Fields)
open TypedArrayWrite (Layout State Primitive fromHeap fromView)
variable {fields : Fields} {c : Layout} {hook : Primitive S} {s t : State S}
  {reply : Objects.Completion Bool}
open Objects.Assign (indexKey)
open Objects.Properties (Hooks)
open TypedImmutableDefine (Event observed readBack Defined Probe Mask Change edited bag order zero)
open TypedImmutableIndex (frozen)
open Values (Text)
open Flow.Linear (machine)
variable {m : Mask} {d : Change} {b reflect bad answer : Bool} {alt : Text}
  {hooks : Hooks S} {event : Event}
open Objects.TypedArrays.Immutable (World)
open Objects.TypedArrays (Element Witness)
open TypedImmutableDefine (copies changes failures denied unchanged Complete)
open TypedImmutableGate (full)
open Flow (Runs)
variable {le : Bool} {e : Element} {w z : World} {kinds : Witness}
  {p : TypedImmutableDefine.Program}
open TypedArrayResize (format)
open ImmutableTrial (convert ValuesOf values_iff Moved moved_iff freeze)

def Trial (p : TypedImmutableDefine.Program) (le : Bool) (e : Element) :=
  ∃ xs, ValuesOf e p.source xs ∧ ∃ w, Moved e le xs w ∧
    Checks w.locked (snap w (full e xs.length 1) le) (format e).big p.alternate

theorem trial_iff : Trial p le e ↔ TypedImmutableDefine.Ran p le e :=
  ⟨fun ⟨xs,c,w,m,a⟩ => ⟨xs,values_iff.mp c,w,moved_iff.mp m,checks_iff.mp a⟩,
    fun ⟨xs,c,w,m,a⟩ => ⟨xs,values_iff.mpr c,w,moved_iff.mpr m,checks_iff.mpr a⟩⟩

def execute (p : TypedImmutableDefine.Program) (reflect le : Bool) (e : Element) : Code Unit Unit :=
  (convert e p.source).bind fun xs =>
    (freeze e le xs).bind fun w =>
      batch w.locked (snap w (full e xs.length 1) le) (format e).big p.alternate reflect

theorem executed (reflect : Bool) (ok : Trial p le e) :
    Trace (execute p reflect le e) () () () := by
  obtain ⟨xs,c,w,m,a⟩ := ok
  obtain ⟨t,ran,_,locked,bytes⟩ := ImmutableTrial.frozen m
  have eq : Same (full e xs.length 1) w t := ⟨m.2.1,locked,bytes⟩
  exact Flow.VM.execution_iff.mpr <| Runs.bind_iff.mpr
    ⟨_,_,Flow.VM.execution_iff.mp c.1,Runs.bind_iff.mpr
    ⟨_,_,Flow.VM.execution_iff.mp ran,batch_run (eq.checks a) reflect⟩⟩

end JsProof.Test262.ImmutableDefineFlow
