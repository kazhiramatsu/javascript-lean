import JModelIteratorObserverEvent

/-!
A replacement return method logs the call and invokes the captured original on the target. Test the arguments length and the empty argument list separately.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.ProxyObserver
open Test262 Objects
open AsyncMachine (Ends relation)
open Assignment.Closing (Hooks)
open Iteration (Record)
open Flow.Linear (Code effect sequence continue_eq fetch insist emit emit_effect
  store store_iff store_read store_write store_bind store_then store_test store_fetch)
open Iteration.From (Config Handle)
open Iteration.Helper (Request)
open GeneratorMeta (V key flag ascii)
open IteratorTrace (Memory Cell data root setLocal localValue)
open IteratorPlan (Method staticRead iterProto iterCtor)
open IteratorShape (ordinary fromId functionProto)
open IteratorStream (Source)
open IteratorFrom (initial cfg func returnFn)
open Keyed.Constructor (nextKey valueKey doneKey)
open Assignment.Closing (returnKey)
open IteratorObserver (Setup ops proxy)

def result (c : Subject) : Action :=
  match c.expected with
  | some id => .done (.normal (.object id))
  | none => emit fun h => IteratorTrace.allocate h (IteratorObserver.output c.setup.output)

theorem result_eq (c : Subject) (h : Memory) :
    effect (result c) h = some (IteratorObserver.returned c h) := by
  rw [result,IteratorObserver.returned]
  cases c.expected <;> rfl

def baseCall (c : Subject) (f : ObjectId) (self : V) (args : List V) : Action :=
  insist (decide (f = c.original)) <|
  insist (decide (self = .object c.target) || decide (self = .object c.proxy)) <|
  insist args.isEmpty (result c)

theorem base_eq (c : Subject) (f : ObjectId) (self : V) (args : List V) (h : Memory) :
    effect (baseCall c f self args) h = IteratorObserver.baseCall c h f self args := by
  rw [baseCall,Flow.Linear.test,Flow.Linear.test,Flow.Linear.test,result_eq,IteratorObserver.baseCall]
  rfl

def invoke (c : Subject) (f : ObjectId) (self : V) (args : List V) : Action :=
  insist (decide (self = .object c.proxy)) <|
    if c.replacement = some f then
      fetch c.setup.callName fun label =>
        (event c.log "call" label returnKey).bind fun _ =>
          fetch ((ArrayCallback.argumentRecord root args).own Assign.lengthKey) fun
            | .data n .. =>
              insist (decide (n = ArrayCallback.indexValue 0) && args.isEmpty)
                (baseCall c c.original (.object c.target) [])
            | _ => .blocked "expected a data descriptor for arguments.length"
    else baseCall c f self args

theorem invoke_eq (c : Subject) (f : ObjectId) (self : V) (args : List V) (h : Memory) :
    effect (invoke c f self args) h = IteratorObserver.invoke c h f self args := by
  rw [invoke,Flow.Linear.test,IteratorObserver.invoke]
  apply continue_eq
  intro _
  by_cases replaced : c.replacement = some f
  · rw [ite_eq_left replaced,ite_eq_left replaced,Flow.Linear.lookup]
    apply continue_eq
    intro label
    rw [Flow.Linear.resume,event_eq]
    apply continue_eq
    intro t
    rw [Flow.Linear.lookup]
    apply continue_eq
    intro d
    cases d with
    | data =>
      dsimp only
      rw [Flow.Linear.test,base_eq]
    | _ => rfl
  · rw [ite_eq_right replaced,ite_eq_right replaced,base_eq]

theorem callback (c : Subject) (f : ObjectId) (self : V) (args : List V) (h : Memory) :
    effect (complete (invoke c f self args)) h = some ((ops c).call f self args h) := by
  rw [complete_eq,invoke_eq]
  rfl

theorem recorded {c : Subject} {h z : Memory} {id : ObjectId} {label : Values.Text}
    {r : Objects.Completion V} (installed : c.replacement = some id) (name : c.setup.callName = some label)
    (ran : Ends (invoke c id (.object c.proxy) []) h r z) :
    ∃ t, Ends (event c.log "call" label returnKey) h () t ∧
      Ends (baseCall c c.original (.object c.target) []) t r z := by
  rw [relation,Flow.Linear.runs_iff,invoke_eq] at ran
  obtain ⟨t,entry,call⟩ := IteratorObserver.called installed name ran
  refine ⟨t,?_,?_⟩
  · rw [relation,store_iff,event_eq]; exact entry
  · rw [relation,Flow.Linear.runs_iff,base_eq]; exact call

end JsProof.JSCert.Registered.ProxyObserver
