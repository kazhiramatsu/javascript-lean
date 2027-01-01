import FlowClassArrayForwardReturn

/-! Frame installation leaves the previous event log untouched. Every
    exit is relative to the exact heap exposed by that activation. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ForwardScripts.ForwardFlow
open Objects
open FrameScripts (Table Closure)
open Flow.Linear (effect fetch insist emit)
open Flow.Linear.Query (Reads)
open Flow (Runs)
open Flow.Callback.Entry (includeHeap Account Change)
open FrameComposition (MachineCode World)

def wrapper (strict : Bool) (fs : Table) (w : Wrapper) : MachineCode V :=
  (includeHeap (enter strict w)).bind fun m => returned strict fs m w.result

theorem wrapper_split {strict fs w h log v t seen} :
    Runs (runtime strict) (wrapper strict fs w) ⟨h,log⟩ v ⟨t,seen⟩ ↔
      ∃ m start, Runs Flow.Linear.machine (enter strict w) h m start ∧
        Runs (runtime strict) (returned strict fs m w.result) ⟨start,log⟩ v ⟨t,seen⟩ := by
  rw [wrapper,Runs.bind_iff]
  constructor
  · rintro ⟨m,world,ready,last⟩
    obtain ⟨u,eq,rfl⟩ := Flow.Linear.Port.runs.mp ready
    exact ⟨m,u,Flow.Linear.runs_iff.mpr eq,last⟩
  · rintro ⟨m,start,ready,last⟩
    exact ⟨m,⟨start,log⟩,Flow.Linear.Port.runs.mpr ⟨start,Flow.Linear.runs_iff.mp ready,rfl⟩,last⟩

theorem wrapper_iff {strict fs w h v t} (log : Log) :
    (∃ seen, Runs (runtime strict) (wrapper strict fs w) ⟨h,log⟩ v ⟨t,seen⟩) ↔
      Forwarded strict fs h w v t := by
  constructor
  · rintro ⟨events,ran⟩
    obtain ⟨m,start,entry,cont⟩ := wrapper_split.mp ran
    obtain ⟨localRun,ready⟩ := entry_iff.mp entry
    exact ⟨m,start,localRun,ready,(returns log).mp ⟨events,cont⟩⟩
  · rintro ⟨m,start,localRun,ready,reply⟩
    obtain ⟨events,cont⟩ := (returns log).mpr reply
    exact ⟨events,wrapper_split.mpr ⟨m,start,entry_iff.mpr ⟨localRun,ready⟩,cont⟩⟩

theorem wrapper_exact (strict fs w h) :
    Account (FrameComposition.run strict) h (wrapper strict fs w) (w.run strict fs h) :=
  fun log _ _ => (wrapper_iff log).trans forward_iff.symm

theorem transferred {strict fs w h log v t seen}
    (run : Runs (runtime strict) (wrapper strict fs w) ⟨h,log⟩ v ⟨t,seen⟩) :
    ∃ m start, Runs Flow.Linear.machine (enter strict w) h m start ∧
      (install h w).node m.id = none ∧ start.node m.id = m.heap.node m.id ∧
      (strict = true → m.links = []) ∧
      ∃ method result after events, Runs (runtime strict) (call strict fs m method)
        ⟨start,log⟩ (.normal result) ⟨after,events⟩ := by
  obtain ⟨m,start,entry,cont⟩ := wrapper_split.mp run
  obtain ⟨fresh,same,links,_⟩ := retained entry
  obtain ⟨method,result,after,called⟩ := ((returns log).mp ⟨seen,cont⟩).first
  exact ⟨m,start,entry,fresh,same m.id,links,method,result,after,(invocation log).mpr called⟩

def consume (v : V) : Caller → Code Unit
  | .discard => .done ()
  | .bind name => emit fun h => ((),FrameScripts.bindName h name v)
  | .truth => match v with
    | .primitive (.flag true) => .done ()
    | _ => .blocked "expected true"
  | .same neg s => fetch (DescriptorScripts.scalarValue s) fun expected =>
      insist (ArrayScripts.same neg v expected) (.done ())

theorem consume_effect (v c h) : Flow.Linear.store (consume v c) h = c.consume v h := by
  cases c with
  | bind | discard => rfl
  | same neg s =>
    rw [consume,Caller.consume]
    cases DescriptorScripts.scalarValue s with
    | none => rfl
    | some expected =>
      dsimp only [fetch,Option.bind_eq_bind,Option.bind_some]
      cases ArrayScripts.same neg v expected <;> rfl
  | truth =>
    cases v with
    | primitive d =>
      cases d with
      | flag b => cases b <;> rfl
      | _ => rfl
    | _ => rfl

end JsProof.Test262.ForwardScripts.ForwardFlow
