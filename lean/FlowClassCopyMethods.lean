import FlowClassCopyPlan
import FlowClassOrdinarySet
import FlowClassLinearFallback
import ObjectCopyOrder

/-! Spread and Object.assign share the source key snapshot, each live
    descriptor check and each Get. They differ on the target write.
    Spread uses CreateDataProperty and assignment uses ordinary Set. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.PropertyTransfer
open Objects (Heap ObjectId Key Object)
open Objects.Assign (Ops Event Request Trace)
open Linear (Code effect sequence machine runs_iff)
variable {S A B : Type}
open Objects.Assign (Boxing ordinary)
open OrdinaryAccess (Dispatcher Dispatches)
open Linear (effect_of_implements)

def create (i : ObjectId) (k : Key) (v : Objects.Value) :
    Code (Heap S) (Objects.Completion Bool) :=
  .read fun h =>
    match h.node i with
    | none => .blocked "missing object"
    | some o =>
      if Objects.Copy.canCreate o k then
        .write (h.setNode i (o.put k (.fresh v))) (.done (.normal true))
      else .done (.normal false)

theorem create_effect (i k v) (h : Heap S) :
    effect (create i k v) h = Objects.Copy.create h i k v := by
  rw [create,effect,Objects.Copy.create]
  cases h.node i with
  | none => rfl
  | some o =>
    dsimp only [Option.map_some]
    cases Objects.Copy.canCreate o k <;> rfl

def assignment (fire : Dispatcher S Empty Empty) (box : Boxing S) : Handler S
  | _,.box v => .action (fun h => box h v) "missing wrapper"
  | _,.keys i => .read fun h =>
    match h.node i with
    | some o => .done (.normal o.ownKeys)
    | none => .blocked "missing source"
  | _,.own i k => .read fun h =>
    match h.node i with
    | some o => .done (.normal (o.own k))
    | none => .blocked "missing source"
  | _,.read i k => .read fun h =>
    OrdinaryAccess.get fire i k (.object i) h.nodes.length
  | _,.write i k v => .read fun h =>
    OrdinaryAccess.set fire i k v (.object i) h.nodes.length

def creating (run : Handler S) : Handler S
  | _,.write i k v => create i k v
  | _,req => run req

variable {call : Objects.Calls S} {fire : Dispatcher S Empty Empty}

theorem assignment_iff (ok : Dispatches machine fire call) (box : Boxing S) :
    Handles (ordinary call box) (assignment fire box) := by
  intro B req h
  cases req with
  | box _ => exact Linear.action _ _ h
  | keys i | own i _ =>
    dsimp only [assignment,effect,Request.invoke,ordinary]
    cases h.node i <;> rfl
  | read i k =>
    dsimp only [assignment,effect]
    exact effect_of_implements (OrdinaryAccess.get_iff ok i k (.object i) h.nodes.length) h
  | write i k v =>
    dsimp only [assignment,effect]
    exact effect_of_implements (OrdinaryAccess.set_iff ok i k v (.object i) h.nodes.length) h

theorem creating_iff {ops : Ops S} {run : Handler S} (ok : Handles ops run) :
    Handles (Objects.Copy.operations ops) (creating run) := by
  intro B req h
  cases req with
  | write i k v => exact create_effect i k v h
  | box v => exact ok (.box v) h
  | keys i => exact ok (.keys i) h
  | own i k => exact ok (.own i k) h
  | read i k => exact ok (.read i k) h

end JsProof.Flow.PropertyTransfer
