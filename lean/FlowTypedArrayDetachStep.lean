import FlowTypedArrayDetachProbe

/-!
Use the capacity produced by the constructor. After one host call,
the postcondition selects the detached branch of the probe, keeping
the original layout, view, buffer identifier and slot offset.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TypedArrayDetachComposition
open Objects TypedArrays Flow.Linear TypedArrayBrands TypedArrayFamily TypedArrayStates TypedArrayDetach
open TypedArrayInstances (Getter)
open DataViewFlow (Trace)
open TypedArrayFactoryComposition (build build_iff followed required detachView release)
variable {l : Layout} {name : String} {args : Arguments} {why : Reason}
  {fb : Calls Unit} {route : Route} {probe : TypedArrayDetach.Probe}
  {e : Element} {f : Factory} {pr : TypedArrayDetach.Program} {strict : Bool}


def afterHost (fb : Calls Unit) (l : Layout) (probe : TypedArrayDetach.Probe)
    (cap : Capacity) : Code Unit Unit :=
  (isolate cap (detachView l)).bind fun result =>
    match result.2 with
    | .detached => observe fb l probe
    | .live _ => .blocked "buffer was not detached"

theorem after_iff (align : l.offset % l.kind.bytes = 0) {n : Nat} :
    Trace (afterHost fb l probe (.live n)) () () () ↔
      TypedArraySetup.Detached l n ∧ Passes l probe := by
  rw [Trace,Flow.VM.execution_iff,afterHost,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨⟨⟨⟩,cap⟩,⟨⟩,host,post⟩
    obtain ⟨h,rfl⟩ := release.mp (Flow.VM.execution_iff.mpr (isolate_iff.mp host).1)
    exact ⟨h,(observed (fb:=fb) align).mp (Flow.VM.execution_iff.mpr post)⟩
  · rintro ⟨h,ok⟩
    exact ⟨((),.detached),(),isolate_iff.mpr
      ⟨Flow.VM.execution_iff.mp (release.mpr ⟨h,rfl⟩),rfl⟩,
      Flow.VM.execution_iff.mp ((observed (fb:=fb) align).mpr ok)⟩

def callback (fb : Calls Unit) (pr : TypedArrayDetach.Program) (f : Factory) (e : Element) :
    Code Unit Unit :=
  Flow.Linear.require (pr.request.ok e = true) <|
    (build pr.request e f).bind fun w =>
      afterHost fb (pr.request.layout e f) pr.probe w.capacity

theorem iteration_iff :
    Trace (callback fb pr f e) () () () ↔ Iteration pr f e := by
  rw [callback,required,Trace,Flow.VM.execution_iff,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨allowed,view,⟨⟩,base,cont⟩
    obtain ⟨made,rfl⟩ := build_iff.mp (Flow.VM.execution_iff.mpr base)
    obtain ⟨host,got⟩ := (after_iff (fb:=fb) (probe:=pr.probe) (l:=pr.request.layout e f)
      (n:=pr.request.capacity e) made.alignment).mp (Flow.VM.execution_iff.mpr cont)
    exact ⟨allowed,made,host,got⟩
  · intro ok
    exact ⟨ok.allowed,_,(),Flow.VM.execution_iff.mp (build_iff.mpr ⟨ok.before,rfl⟩),
      Flow.VM.execution_iff.mp ((after_iff (fb:=fb) (l:=pr.request.layout e f)
        ok.before.alignment).mpr ⟨ok.host,ok.after⟩)⟩

end JsProof.Test262.TypedArrayDetachComposition
