import FlowTypedSequenceGrid
import FlowTypedStaticValuesPorts

/-! The method is looked up on the concrete constructor. A normal
claim compares the exact completed column for all accepted encodings.
An abrupt claim instead checks the throwing operation, empty write
prefix and identity of the caught error. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedStaticValuesComposition
open TypedStaticValues
open Objects.TypedArrays.Static (End)
open Objects.TypedArrays (Element)
open Objects.DataViews (Encoding History Admits)
open TypedArrayStates (target targetId)
open TypedArrayFamily (Factory Features)
open Flow.Linear (Code machine expansion effect sequence fetch require require_iff isolate isolate_iff)
open Flow (Runs)
open DataViewFlow (Trace)
open GeneratorMeta (V key)
open ByteConversions (Column atIndex)
open TypedArrayFactoryComposition (followed required build build_iff)
variable {b : Batch} {h : Memory} {e : Element} {z : End TypedStaticValues.State}
  {xs ys : Column} {p : TypedStaticValues.Program} {le : Bool} {f : Factory}
open TypedSequencePlans (Report finish Eventually invoke invoke_iff)
open TypedCtorNewComposition (expect expect_iff)
open TypedStaticGate.Id (typed)

def Results (b : Batch) (z : End TypedStaticValues.State) (e : Element) : Claim → Prop
  | .values xs _ count =>
    Trace (expect (complete b z count)) () () () ∧ Images b z.heap e xs
  | .raises test =>
    Trace (require (z.phase = b.origin) <| require (z.heap.extra.raw = []) <|
      expect (signalled z test = true)) () () ()

theorem signal_iff {test : Bool} : signalled z test = true ↔ Signal z test := by
  refine ⟨signal,?_⟩
  cases test with
  | false => exact fun ok => decide_eq_true ok
  | true =>
    rintro ⟨id,seen,thrown,node⟩
    rw [signalled,ite_eq_left rfl,seen]
    exact decide_eq_true ⟨thrown,node⟩

theorem results_iff {claim : Claim} : Results b z e claim ↔ Observed b z e claim := by
  cases claim with
  | values =>
    rw [Results,expect_iff,images_iff]
    exact ⟨fun ⟨normal,views⟩ => .value normal views,fun ok => by
      cases ok with
      | value normal views => exact ⟨normal,views⟩⟩
  | raises =>
    rw [Results,required,required,expect_iff,signal_iff]
    exact ⟨fun ⟨phase,raw,caught⟩ => .caught phase raw caught,fun ok => by
      cases ok with
      | caught phase raw caught => exact ⟨phase,raw,caught⟩⟩

def Resolved (b : Batch) :=
  let h := initial b.input
  TypedIntrinsic.Read (call b) h typed (key b.input.method.name) h.nodes.length
    (.normal (.object b.input.method.id)) h

theorem resolved_iff : Resolved b ↔ Lookup b := TypedIntrinsic.trace_iff

def step (b : Batch) (n : Nat) (_ : Factory) (e : Element) : Code Unit (Report TypedStaticValues.State) :=
  invoke (port b) b.context (ops b e) (initial b.input) n

def Post (b : Batch) (z : End TypedStaticValues.State) (_ : Factory) (e : Element) :=
  Resolved b ∧ Supported b z.heap e ∧ Allocated b z.heap e ∧
    Trace (expect (Check b z)) () () () ∧ Results b z e b.claim

theorem step_iff :
    (Eventually (fun n => Trace (step b n f e) () (finish z) ()) ∧ Post b z f e) ↔
      Verified b z e := by
  unfold step Post
  rw [invoke_iff (models b e),resolved_iff,allocated_iff,expect_iff,results_iff]
  exact ⟨fun ⟨run,read,ok,size,valid,post⟩ => ⟨read,run,ok,size,valid,post⟩,
    fun v => ⟨v.run,v.resolved,v.support,v.size,v.valid,v.post⟩⟩

end JsProof.Test262.TypedStaticValuesComposition
