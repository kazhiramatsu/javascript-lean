import FlowTypedImmutableInvoke
import FlowTypedImmutableConvert
import Test262TypedImmutableGate

/-! Run the original and expected columns separately. In the sort
case a second rejection is required for the zero-length receiver. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ImmutableTrial
open Objects.TypedArrays.Immutable (Access World Protection Method)
open Objects.TypedArrays (Element Witness)
open Objects.DataViews (Bytes zeros)
open Flow.Linear (Code machine)
open DataViewFlow (Trace)
open Values (Datum Number)
open ByteConversions (Column)
open TypedArrayFamily (Family Factory Features)
variable {e : Element} {le : Bool} {m : Method} {w : World} {n i : Nat}
  {s t : Bytes} {xs ys : Column} {x : Datum}
open TypedImmutableGate (Ran full)
open Flow.Linear (isolate isolate_iff require require_iff)
open Flow (Runs)
variable {p : TypedImmutableGate.Program}

def Trial (p : TypedImmutableGate.Program) (le : Bool) (e : Element) :=
  ∃ xs, ValuesOf e p.input xs ∧ ValuesOf e p.expected xs ∧
    Rejection p.method e le xs ∧ (∃ mem, Loaded e le xs 2 mem) ∧
    (p.method = .sort true → Rejection p.method e le [])

theorem trial_iff : Trial p le e ↔ Ran p le e :=
  ⟨fun ⟨xs,a,b,c,⟨s,h⟩,last⟩ => ⟨xs,values_iff.mp a,values_iff.mp b,rejection_iff.mp c,
    ⟨s,loaded_iff.mp h⟩,fun eq => rejection_iff.mp (last eq)⟩,
   fun ⟨xs,a,b,c,⟨s,h⟩,last⟩ => ⟨xs,values_iff.mpr a,values_iff.mpr b,rejection_iff.mpr c,
    ⟨s,loaded_iff.mpr h⟩,fun eq => rejection_iff.mpr (last eq)⟩⟩

def again (op : Method) (e : Element) (le : Bool) : Code Unit Unit :=
  if op = .sort true then probe op e le [] else .done ()

theorem repeated (ok : m = .sort true → Rejection m e le []) :
    Trace (again m e le) () () () := by
  rw [again]
  split
  · exact probe_run (ok ‹_›)
  · exact Flow.VM.execution_iff.mpr .done

def execute (p : TypedImmutableGate.Program) (le : Bool) (e : Element) : Code Unit Unit :=
  (convert e p.input).bind fun xs =>
    (probe p.method e le xs).bind fun _ =>
      (convert e p.expected).bind fun expected =>
        (isolate zeros (TypedFill.fill (full e expected.length 2) le 0 expected)).bind fun _ =>
          require (xs = expected) (again p.method e le)

theorem executed (ok : Trial p le e) : Trace (execute p le e) () () () := by
  obtain ⟨xs,input,expected,denied,⟨s,⟨⟨mem,writes,_⟩,_⟩⟩,more⟩ := ok
  exact Flow.VM.execution_iff.mpr (Runs.bind_iff.mpr
    ⟨xs,(),Flow.VM.execution_iff.mp input.1,Runs.bind_iff.mpr
      ⟨(),(),Flow.VM.execution_iff.mp (probe_run denied),Runs.bind_iff.mpr
        ⟨xs,(),Flow.VM.execution_iff.mp expected.1,Runs.bind_iff.mpr
          ⟨_,(),isolate_iff.mpr ⟨Flow.VM.execution_iff.mp writes,rfl⟩,
            require_iff.mpr ⟨rfl,Flow.VM.execution_iff.mp (repeated more)⟩⟩⟩⟩⟩)

end JsProof.Test262.ImmutableTrial
