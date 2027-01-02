import FlowClassStringChainObserve

/-! Complete Script traces for direct and borrowed string calls.
    These use the same conversion machinery as search and split. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringCalls.CallFlow
open Objects
open Flow.Linear (effect sequence fetch insist machine emit expectTrue Confirms)
open Flow.Linear.Query (Reads)
open Flow.Linear.Gate (receiving allowed allow found given)
open Flow.Linear.Commands (receipt)
open Values (Text Datum Number)
open PrimitiveHome (key)
open StringScripts (World State getter)
open StringScripts.StringFlow (Code V OutcomeCode get get_effect fire fires allocate)
open Flow.Linear (effect_of_implements)
open StringCalls.ArgumentFlow (input input_effect asText asText_effect)
open ArgumentFlow (args_effect)
open StringSplit.SplitFlow (load)
open Flow.StringPlan (compile)

def command : Statement → Code Unit
  | .bind name value => (input value).bind fun v => .read fun h =>
    .write (remember name v h) (.done ())
  | .transfer target m => transfer target m
  | .observe o => checkObservation o

theorem command_iff {s h t} : Flow.Runs machine (command s) h () t ↔ Step h s t := by
  cases s with
  | bind name value =>
    rw [command,Flow.Runs.bind_iff]
    constructor
    · rintro ⟨v,u,first,next⟩
      rw [Flow.Linear.runs_iff,input_effect] at first
      rw [Flow.Runs.read_iff,Flow.Runs.write_iff,Flow.Runs.done_iff] at next
      rw [← next.2]
      exact .bind first
    intro yes
    cases yes with
    | bind hit =>
      refine ⟨_,_,?_,.read (.write .done)⟩
      rw [Flow.Linear.runs_iff,input_effect]
      exact hit
  | transfer dest m =>
    rw [command,Flow.Linear.Commands.exact_run (transfer_effect ..),borrow_iff]
    exact ⟨Step.transfer,fun yes => by cases yes; assumption⟩
  | observe o =>
    rw [command,checkObservation_iff]
    exact ⟨Step.observe,fun yes => by cases yes; assumption⟩

def Trace (h : World) (p : Program) (u : World) :=
  Flow.VM.Trace Flow.Linear.expansion (Flow.VM.start (Flow.Series.compile command p) h)
    (Flow.VM.start (.done ()) u)

theorem append {h p q u} : Trace h (p ++ q) u ↔ ∃ t, Trace h p t ∧ Trace t q u :=
  Flow.Series.trace_append

theorem trace_iff {h p u} : Trace h p u ↔ Runs h p u := by
  rw [Trace,Flow.VM.execution_iff]
  induction p generalizing h u with
  | nil =>
    rw [Flow.Series.empty]
    exact ⟨fun eq => eq ▸ Runs.nil,fun yes => by cases yes; rfl⟩
  | cons s p ih =>
    rw [Flow.Series.cons]
    refine ⟨fun ⟨_,a,b⟩ => .cons (command_iff.mp a) (ih.mp b),?_⟩
    intro yes
    cases yes with
    | cons a b => exact ⟨_,command_iff.mpr a,ih.mpr b⟩

def Complete (p : Program) := observes p = true ∧ ∃ t, Trace initial p t

theorem complete_iff {p} : Complete p ↔ Verified p :=
  ⟨fun ⟨ok,_,hit⟩ => ⟨specified,ok,_,trace_iff.mp hit⟩,
   fun ⟨_,ok,_,hit⟩ => ⟨ok,_,trace_iff.mpr hit⟩⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ a b ts p, LexedWith (DataViewNumericScan.lexCut a b) strict effective ts ∧
    parse ts = some p ∧ Complete p

theorem pass_iff {strict effective} : Pass strict effective ↔ StringCalls.Pass strict effective :=
  ⟨fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mp w⟩,
   fun ⟨a,b,ts,p,l,r,w⟩ => ⟨a,b,ts,p,l,r,complete_iff.mpr w⟩⟩

end JsProof.Test262.StringCalls.CallFlow
