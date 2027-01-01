import FlowClassTrapFrameDispatch
import FlowClassTrapFrameSetup

/-! Save a call's returned value before the next command. The state
    projection updates only the store and keeps the trap definition fixed. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 15000
namespace JsProof.Test262.ProxyCall.TrapFlow
open Objects
open GeneratorMeta (V Store key flag num)
open Flow.Linear (effect sequence fetch insist machine emit isolate)
open Flow.Linear.Query (Reads)
open Flow.Linear.Commands (receipt)

def receiveResult (v : V) : Output → Code (List Event)
  | .discard => .done []
  | .save x => (declare x v).bind fun _ => .done []
  | .check a => .read fun s =>
    (verify (topLevel s) (.same (.value v) a)).bind fun e => .done [e]

theorem receive_effect (v out s) :
    effect (receiveResult v out) s = receive s v out := by
  cases out with
  | discard => rfl
  | save x =>
    rw [receiveResult,sequence,declare_effect,receive]
    cases s.declare x v <;> rfl
  | check =>
    rw [receiveResult,effect,receive]
    apply (verify_read ..).then_do
    intro e
    rfl

def storeCell : Flow.Linear.Cell World StoreState where
  get := World.store
  put := World.update
  readBack _ _ := rfl
  untouched _ := rfl
  overwrite _ _ _ := rfl

def command : Command → Flow.Linear.Code World (List Event)
  | .intro i => (storeCell.embed (initial i)).bind fun _ => .done []
  | .reset x a => .read fun w =>
    (term (topLevel w.store) a).bind fun v =>
    (storeCell.embed (assign x v)).bind fun _ => .done []
  | .observe a => .read fun w =>
    (verify (topLevel w.store) a).bind fun e => .done [e]
  | .run req out => .read fun w =>
    (storeCell.embed (issue w.active req)).bind fun r =>
    (storeCell.embed (receiveResult r.1 out)).bind fun rest => .done (r.2 ++ rest)

theorem command_effect (cmd w) : effect (command cmd) w = step w cmd := by
  cases cmd with
  | intro i =>
    rw [command,sequence,Flow.Linear.Cell.embedded,initial_effect,step]
    change (Option.bind (((w.store.initial i).map receipt).map _) _) = _
    cases w.store.initial i <;> rfl
  | reset x a =>
    rw [command,effect,step]
    apply (term_read w (topLevel w.store) a).then_do
    intro v
    rw [sequence,Flow.Linear.Cell.embedded,assign_effect]
    change (Option.bind (((w.store.assign x v).map receipt).map _) _) = _
    cases w.store.assign x v <;> rfl
  | observe a =>
    rw [command,effect,step]
    apply (verify_read w (topLevel w.store) a).then_do
    intro e
    rfl
  | run req out =>
    rw [command,effect,step,sequence,Flow.Linear.Cell.embedded,issue_effect]
    dsimp only [storeCell]
    cases dispatch w req with
    | none => rfl
    | some result =>
      obtain ⟨v,es,t⟩ := result
      dsimp only [Option.bind_eq_bind,Option.bind_some,Option.map_some,pack]
      rw [sequence,Flow.Linear.Cell.embedded,receive_effect]
      dsimp only [World.update]
      cases receive t v out <;> rfl

end JsProof.Test262.ProxyCall.TrapFlow
