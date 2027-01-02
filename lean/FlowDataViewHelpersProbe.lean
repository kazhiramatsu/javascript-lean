import FlowDataViewHelpersConstructor
import FlowPropertiesState
import FlowPropertiesIssue

/-!
The two successive DefineOwnProperty operations consume the same object.
The helper checks write, restoration, enumerability and deletion on the
result. Its only persistent edit is deletion of the observed key.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.DataViewHelpersComposition
open Objects Objects.DataViews DataViewHelpers Flow.Linear
open DataViewFlow (Trace)
open DataViewDirectComposition (arguments arguments_iff counted converted reserve reserved)
open DataViewBytesComposition (index)
variable {p : DataViewHelpers.Program} {s : Setup} {r : DataViewHelpers.Result} {c : Counter} {q : Shape}
    {a b : Object} {h post : Heap Unit} {observer : Calls Unit} {helper : Helper} {strict : Bool}


def write (k : Key) (fields : Objects.Properties.Fields) : Code Object Unit :=
  update (fun o => Objects.Properties.define o k fields)

def extend (q : Shape) : Code Object Object :=
  .read fun initial =>
    insist initial.extensible <|
      (write q.firstKey {}).bind fun _ =>
        .read fun first =>
          insist (first.own (.string q.own)).isSome <|
            (write q.secondKey q.value.fields).bind fun _ => .done first

theorem extend_eq (q : Shape) :
    effect (extend q) DataViewDirect.viewObject = DataViewHelpers.extend q := by
  rw [extend,effect,test,DataViewHelpers.extend]
  apply continue_eq
  intro _
  rw [resume,write,update_eq]
  apply continue_eq
  intro first
  rw [effect,test]
  apply continue_eq
  intro _
  rw [resume,write,update_eq]
  apply continue_eq
  intro second
  rfl

theorem extend_iff :
    Trace (extend q) DataViewDirect.viewObject a b ↔ Extended q a b := by
  rw [Trace,trace_iff,extend_eq,DataViewHelpers.extend_iff]

def Probe (q : Shape) (b : Object) (h : Heap Unit) (observer : Calls Unit)
    (post : Heap Unit) :=
  let result := h.allocate b
  Flow.VM.Trace (PropertyComposition.expand observer [])
    (Flow.VM.start (PropertyComposition.probe observer result.1 (.string q.observed)
      q.expected.value (trial q.expected.value) q.expected.writable) result.2)
    (Flow.VM.start (.done ()) post)

theorem probe_iff : Probe q b h observer post ↔
    let result := h.allocate b
    Properties.Probed observer result.2 result.1 (.string q.observed)
      q.expected.value (trial q.expected.value) q.expected.writable post :=
  Flow.VM.execution_iff.trans PropertyComposition.probe_iff

def final (q : Shape) (b : Object) (h : Heap Unit) :=
  let out := h.allocate b
  out.2.setNode out.1 (b.erase (.string q.observed))

theorem final_eq (done : Probe q b h observer post) : post = final q b h := by
  obtain ⟨o,node,_,last⟩ := PropertyComposition.final_heap (probe_iff.mp done)
  cases Option.some.inj ((h.node_allocate b).symm.trans node)
  exact last

structure VerifiedBy (q : Shape) (r : DataViewHelpers.Result) (a b : Object) : Prop where
  made : CreatedBy q.setup r
  extended : Trace (extend q) DataViewDirect.viewObject a b
  descriptor : b.own (.string q.observed) = some q.expected.descriptor
  hidden : q.expected.enumerable = false
  configurable : q.expected.configurable = true
  changed : ∀ h observer, Probe q b h observer (final q b h)

theorem verified_iff : VerifiedBy q r a b ↔ Verified q r a b := by
  constructor
  · intro ok
    exact ⟨created_iff.mp ok.made,extend_iff.mp ok.extended,ok.descriptor,ok.hidden,
      ok.configurable,fun h observer => ⟨_,probe_iff.mp (ok.changed h observer)⟩⟩
  · intro ok
    refine ⟨created_iff.mpr ok.built,extend_iff.mpr ok.additions,ok.descriptor,
      ok.hidden,ok.configurable,?_⟩
    intro h observer
    obtain ⟨post,ran⟩ := ok.probes h observer
    have hit : Probe q b h observer post := probe_iff.mpr ran
    exact final_eq hit ▸ hit

end JsProof.Test262.DataViewHelpersComposition
