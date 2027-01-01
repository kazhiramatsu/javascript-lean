import FlowClassYieldSpreadData

/-! Reuse the ordinary property transfer machine. The source's key
    enumeration and each descriptor check and Get are executed before
    creating the corresponding target data property. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Test262.YieldSpread.YieldFlow
open Values (Datum Text)
open Objects (ObjectId)
open Flow.Linear (Code Cell emit effect machine sequence fetch insist lookup test
  isolate isolate_eq)
open Flow.PropertyTransfer (Handler Handles assignment creating assignment_iff creating_iff
  compile compiled pack)

def copy : Handler Classes.Memory :=
  assignment (fun _ _ _ => .done .typeError) Objects.Assign.noBox

theorem copy_handles : Handles copyOps copy :=
  assignment_iff (call := fun _ _ _ h => (.typeError,h))
    (fun _ _ _ => Flow.Effect.Implements.done _) Objects.Assign.noBox

def spreadObject (i : ObjectId) (v : V) : Code Data Unit :=
  .read fun d =>
    insist (d.plain.contains i && d.copyable i v) <|
    (store.embed (compile (creating copy) (Objects.Copy.program i v []))).bind fun r =>
      match r.1 with
      | .normal () => .done ()
      | _ => .blocked "object spread failed"

theorem spread_object (i v d) :
    effect (spreadObject i v) d = (d.spreadObject i v).map (fun t => ((),t)) := by
  unfold spreadObject Data.spreadObject Objects.Copy.run
  rw [effect]
  cases (d.plain.contains i && d.copyable i v)
  · rfl
  change effect (Flow.Plan.bind _ _) d = _
  rw [sequence,Cell.embedded,compiled (creating_iff copy_handles)]
  dsimp only [store]
  cases (Objects.Copy.program i v []).run (Objects.Copy.operations copyOps) d.heap with
  | none => rfl
  | some receipt =>
    cases receipt with
    | mk out _ _ => cases out <;> rfl

theorem spread_object_iff {i v d t} :
    Flow.Runs machine (spreadObject i v) d () t ↔ ObjectSpread d i v t := by
  rw [Flow.Linear.runs_iff,spread_object]
  constructor
  · intro got
    cases ran : d.spreadObject i v with
    | none => rw [ran] at got; cases got
    | some u =>
      rw [ran] at got
      cases got
      exact object_spread ran
  · intro ran
    rw [object_spread_run ran]
    rfl

end JsProof.Test262.YieldSpread.YieldFlow
