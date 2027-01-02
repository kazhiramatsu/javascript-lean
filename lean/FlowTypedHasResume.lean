import FlowTypedHasProxy

/-! Catch the expected fresh exception and resume in its post-state.
The following define must target the same receiver and the final
membership check cannot replay the first trap. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedHasComposition
open TypedHas
open TypedArrayIndex (Snapshot Classified)
open Objects (Heap Key ObjectId)
open Objects.TypedArrays (Element)
open TypedArrayFamily (Factory)
open GeneratorMeta (key flag V)
open Flow.Linear (Code effect machine fetch)
open DataViewFlow (Trace)
variable {a : Snapshot} {p : TypedHas.Program} {h t : H}
  {e : Element} {f : Factory}
open Objects.Assign (indexKey)
open TypedSetSlotsComposition (put)
open Flow.ProxyPresence (connect)
open Flow.Linear (isolate require)

def defineOwn : Code H Unit :=
  .read fun h => fetch (h.node 0) fun o =>
    (isolate o (put foo {value:=some val})).bind fun result =>
      .write (h.setNode 0 result.2) (.done ())

theorem defined (ok : Proxy a) : Trace defineOwn after () finalHeap := by
  rw [Trace,Flow.VM.execution_iff,defineOwn,Flow.Runs.read_iff,Flow.Linear.fetch_runs]
  refine ⟨attached,rfl,Flow.Runs.bind_iff.mpr ⟨((),installedFoo),after,?_,.write .done⟩⟩
  exact Flow.Linear.isolate_iff.mpr ⟨Flow.VM.execution_iff.mp ok.define,rfl⟩

def sequence (a : Snapshot) : Code H (List Bool) :=
  (connect link 0 4).bind fun _ =>
  (ask a (indexKey 0)).bind fun
    | .normal present => (ask a (indexKey 1)).bind fun
      | .normal absent => (ask a foo).bind fun
        | .throwValue (.object err) =>
          require (err = 8) <| defineOwn.bind fun _ =>
          (ask a foo).bind fun
            | .normal final => .done [present,absent,final]
            | _ => .blocked "post-catch observation failed"
        | _ => .blocked "expected the has trap to throw"
      | _ => .blocked "invalid index was not local"
    | _ => .blocked "valid index was not local"

theorem resumed (ok : Proxy a) :
    Trace (sequence a) start [true,false,true] finalHeap := by
  rw [Trace,Flow.VM.execution_iff,sequence]
  refine Flow.Runs.bind_iff.mpr ⟨_,_,Flow.VM.execution_iff.mp ok.link,?_⟩
  refine Flow.Runs.bind_iff.mpr ⟨_,_,Flow.VM.execution_iff.mp ok.found,?_⟩
  refine Flow.Runs.bind_iff.mpr ⟨_,_,Flow.VM.execution_iff.mp ok.absent,?_⟩
  refine Flow.Runs.bind_iff.mpr ⟨_,_,Flow.VM.execution_iff.mp ok.raised,?_⟩
  refine Flow.Linear.require_iff.mpr ⟨rfl,?_⟩
  refine Flow.Runs.bind_iff.mpr ⟨_,_,Flow.VM.execution_iff.mp (defined ok),?_⟩
  exact Flow.Runs.bind_iff.mpr ⟨_,_,Flow.VM.execution_iff.mp ok.final,.done⟩

end JsProof.Test262.TypedHasComposition
