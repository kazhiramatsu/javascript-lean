import FlowPromiseBirthRealm
import Test262PromiseBirthLaws

/-! Checking the executor precedes GetPrototypeFromConstructor. Only a
successful own or inherited prototype read can allocate the promise.
The resulting frame captures its exact receiver and both arguments. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.PromiseBirthComposition
open PromiseBirth
open Objects (ObjectId Key)
open GeneratorMeta (Store key)
open Flow.Linear
open Flow.Linear.Query (eval)

def enter (strict : Bool) (s : State) (e : Executor) (id : ObjectId) (h : Store) :
    Query.Op Receipt :=
  (isolate (s.heapAfter h) (PromiseSurfaceComposition.fresh s.memory)).bind fun result =>
    let p := result.1
    let t := {s with memory := p.tasks, world := result.2, live := some p.promise}
    .read fun _ =>
      let f := frame strict p
      .done ⟨t,.executed id p f,f.execute e⟩

def proceed (strict : Bool) (s : State) (e : Executor) (id : ObjectId) :
    Objects.Outcome Unit V → Query.Op Receipt
  | (.throwValue (.object err),h) => .done (failAccess s id err h)
  | (.normal (.object parent),h) =>
      if parent = PromiseSurface.proto then enter strict s e id h else .blocked "unknown prototype"
  | _ => .blocked "unexpected prototype completion"

theorem proceed_eq (strict : Bool) (s : State) (e : Executor) (id : ObjectId)
    (out : Objects.Outcome Unit V) :
    eval (proceed strict s e id out) = PromiseBirth.resume strict s e id out := by
  obtain ⟨r,h⟩ := out
  cases r with
  | typeError => rfl
  | throwValue v => cases v <;> rfl
  | normal v =>
    cases v with
    | object parent =>
      rw [proceed,PromiseBirth.resume]
      by_cases same : parent = PromiseSurface.proto
      · rw [ite_eq_left same,ite_eq_left same,enter,Query.bind,Query.run,
          PromiseSurfaceComposition.fresh_eq]; rfl
      · rw [ite_eq_right same,ite_eq_right same]; rfl
    | _ => rfl

def start (strict : Bool) (s : State) (e : Executor) (id : ObjectId) : Query.Op Receipt :=
  insist (s.world.role id).constructible <|
    if e.callable then (readParent s id).bind (proceed strict s e id)
    else .done {after := s,event := .bad id}

theorem start_eq (strict : Bool) (s : State) (e : Executor) (id : ObjectId) :
    eval (start strict s e id) = launch strict s e id := by
  rw [start,insist,launch]
  cases (s.world.role id).constructible with
  | false => rfl
  | true =>
    cases e.callable with
    | false => rfl
    | true =>
      rw [ite_eq_left rfl,ite_eq_left rfl,Query.bind,read_eq]
      cases s.read id with
      | none => rfl
      | some out => exact proceed_eq strict s e id out

def attempt (strict : Bool) (s : State) (q : Request) : Query.Op Receipt :=
  fetch (s.resolve q.site) fun
    | none => .done {after := s,event := .missing}
    | some id => start strict s q.executor id

theorem attempt_eq (strict : Bool) (s : State) (q : Request) :
    eval (attempt strict s q) = construct strict s q := by
  rw [attempt,construct]
  rcases s.resolve q.site with _|_|id
  · rfl
  · rfl
  · exact start_eq strict s q.executor id

def Created (strict : Bool) (s : State) (q : Request) (r : Receipt) :=
  Flow.VM.Trace expansion (Flow.VM.start (attempt strict s q) ())
    (Flow.VM.start (.done r) ())

theorem created_iff (strict : Bool) (s : State) (q : Request) (r : Receipt) :
    Created strict s q r ↔ Construct strict s q r := by
  rw [Created,Query.trace,attempt_eq,construct_iff]

theorem before_poison (strict : Bool) (exec : Executor) (invalid : exec.callable = false) :
    Created strict poisoned ⟨.bound,exec⟩ {after := poisoned,event := .bad bound} :=
  (created_iff ..).mpr (PromiseBirth.before_poison strict exec invalid)

theorem enters_poison (strict : Bool) (exec : Executor) (valid : exec.callable = true) :
    let error := poisoned.world.heap.allocate {prototype := some GeneratorMeta.objectProto}
    Created strict poisoned ⟨.bound,exec⟩ (failAccess poisoned bound error.1 error.2) :=
  (created_iff ..).mpr (PromiseBirth.enters_poison strict exec valid)

end JsProof.Test262.PromiseBirthComposition
