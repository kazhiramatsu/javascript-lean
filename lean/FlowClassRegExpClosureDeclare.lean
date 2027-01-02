import FlowClassRegExpClosureFields
import Test262RegExpClosureRows

/-! Declarations update the registry and binding together. Replacing exec allocates its closure before setting the property on the resolved object. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpClosures.ClosureFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence machine fetch insist expectTrue Confirms)
open Flow.Linear.Query (Reads)
open Flow.Linear.Commands (receipt)
open Flow.Linear.Gate (receiving changed)
open StringScripts (World State getter proto)
open StringScripts.StringFlow (Code V OutcomeCode fire fires allocate raise)
open StringCast.CastFlow (loadPlan loadPlan_iff)
open RegExpMatch.AccessFlow (load load_effect path path_effect resolves assign assign_effect assigned)
open RegExpCursor.CursorFlow (protect protect_effect locked_iff)
open RegExpProtocol.ProtocolFlow (observe observe_iff)
open RegExpArray.ArrayFlow (create_effect)
open RegExpIterator (functionPrototype)
open Values (Datum Text)

def construct : Initializer → ScriptCode V
  | .value e => heap.embed (value top e)
  | .function b => (function b).bind fun i => .done (.object i)
  | .object fields => (heap.embed (allocate (proto 0))).bind fun i =>
    (entries i fields).bind fun _ => .done (.object i)
  | .regexp pat => (heap.embed (RegExpArray.ArrayFlow.create pat)).bind fun c => .read fun x =>
    .write {x with literals := (c.id,pat) :: x.literals} (.done (.object c.id))

theorem construct_effect (init x) :
    effect (construct init) x = create x init := by
  cases init with
  | value e =>
    rw [construct,heap.embedded,value_effect,create]
    dsimp only [heap]
    cases term top x.heap e <;> rfl
  | object fields =>
    rw [construct,sequence]
    change effect ((entries _ fields).bind _) _ = _
    rw [sequence,entries_effect,create]
    dsimp only [heap]
    cases fill (x.heap.allocate (proto 0)).1 {x with heap := (x.heap.allocate (proto 0)).2}
      fields <;> rfl
  | regexp => rfl
  | function => rfl

def binding (name : String) (init : Initializer) : ScriptCode Unit :=
  .read fun x => insist (x.heap.extra.binding name).isNone <|
    (construct init).bind fun v => .read fun t =>
    .write {t with heap := write t.heap name v} (.done ())

theorem binding_effect (name init x) :
    effect (binding name init) x = (declare x name init).map receipt := by
  rw [binding,effect,declare]
  cases (x.heap.extra.binding name).isNone with
  | false => rfl
  | true =>
    rw [insist,ite_eq_left rfl,ite_eq_left rfl]
    apply Flow.Linear.Gate.value (construct_effect init x)
    intros
    rfl

def update (name : String) (b : Body) : ScriptCode Unit :=
  .read fun x => fetch (Base.id top x.heap (.named name)) fun i =>
  (function b).bind fun fn =>
    heap.embed (assign i RegExpExec.execKey (.object fn))

theorem update_effect (name b x) :
    effect (update name b) x = (replace x name b).map receipt := by
  rw [update,effect,replace]
  apply Flow.Linear.Gate.found
  intro i
  rw [sequence,function_effect]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  rw [heap.embedded,assign_effect]
  dsimp only [heap]
  cases RegExpMatchReject.put (x.allocate b).2.heap i RegExpExec.execKey
    (.object (x.allocate b).1) <;> rfl

end JsProof.Test262.RegExpClosures.ClosureFlow
