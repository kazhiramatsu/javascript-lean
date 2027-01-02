import FlowTypedImmutableRun
import FlowTypedImmutableVisits

/-! Check the complete ordered descriptor, write, read, enumeration,
deletion and heap outcomes for both elements of each helper visit. -/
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
open Flow.Linear (require require_iff)
open TypedArrayOrdinary (start call)
open TypedImmutableDescriptor (Tokens lexAll parse verify)

local instance : DecidableEq (Objects.Completion Objects.Value × Key × Bool × TypedArrayOrdinary.Store) :=
  inferInstance

local instance : DecidableEq Result := by unfold Result; infer_instance

def execute (p : TypedImmutableDescriptor.Program) (le : Bool) (e : Element) : Code Unit Unit :=
  (inspect p le e (fun _ _ => none) call start).bind fun pair =>
    require (pair = (expected e p.left 0 start, expected e p.right 1 start)) (.done ())

theorem executed (ok : Trial p le e) : Trace (execute p le e) () () () :=
  Flow.VM.execution_iff.mpr <| Flow.Runs.bind_iff.mpr
    ⟨_,_,Flow.VM.execution_iff.mp (observed ok (fun _ _ => none) call start),
      require_iff.mpr ⟨rfl,.done⟩⟩

def Checked (p : TypedImmutableDescriptor.Program) :=
  ImmutableTrial.Suite (execute p) (Trial p)

theorem checked_iff : Checked p ↔ TypedImmutableDescriptor.Passed p :=
  ImmutableTrial.suite_iff (fun _ _ => trial_iff) (fun _ _ => executed)

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Checked p

theorem pass_iff {strict : Bool} {effective : String} :
    Pass strict effective ↔ TypedImmutableDescriptor.Pass strict effective :=
  ⟨fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,checked_iff.mp x⟩,
    fun ⟨ts,p,l,r,x⟩ => ⟨ts,p,l,r,checked_iff.mpr x⟩⟩

theorem passBoth {src header body : String} {ts : Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (read : parse ts = some p)
    (checked : verify p = true) (mode : Bool) : Pass mode (script mode src) :=
  pass_iff.mpr (TypedImmutableDescriptor.passBoth bind comment lex read checked mode)

end JsProof.Test262.ImmutableProbe
