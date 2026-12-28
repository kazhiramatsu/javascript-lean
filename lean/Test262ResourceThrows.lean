import Test262ResourceBrandState
import Test262ResourceQueue

/-! Positive path through assert.throwsAsync from the pinned helper.
The constructor of the rejection is inspected by a reaction on the
intermediate settlement promise. Resolution of the outer promise with
the chained promise schedules a distinct adoption job. No synchronous
exception or unrelated rejection is accepted. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 3500000
namespace JsProof.Test262.ResourceReject
open Objects ResourceStack ResourceBuiltin ResourceBrand ResourceQueue
open GeneratorMeta (V key ascii num flag str)
open ResourcePromise (World)

def enqueue (s : State) (task : Task) : State :=
  let jobs := {s.jobs with queue := s.jobs.queue ++ [(s.handlers.length,ResourcePromise.success)]}
  {s.save jobs with handlers := s.handlers ++ [task]}

def listen (s : State) (outer output : Nat) : Option State := do
  let (bridge,t) := promise s
  let (_,t) ← thenDo t output (.forward bridge)
  let (checked,t) ← thenDo t bridge (.checkType 20)
  let t := enqueue t (.adopt checked outer)
  subscribe t outer .observe

def schedule (outer : Nat) : List Task :=
  [.forward (outer+2) (outer+3),.adopt (outer+4) outer,.checkType 20 (outer+4),
    .forward outer (outer+5),.observe]

def complete (outer : Nat) (s : State) : Prop :=
  s.executed = schedule outer ∧ s.finished = some ResourcePromise.success ∧
    s.jobs.queue.isEmpty = true ∧ s.jobs.unhandled.isEmpty = true ∧ s.jobs.fresh = outer+6

instance (outer : Nat) (s : State) : Decidable (complete outer s) := by
  unfold complete
  infer_instance

def expectRejection (outer : Nat) (p : World) (x : V) : Option World := do
  guard (Resources.read .async x p).isNone
  let (j,t) ← ResourcePromise.immediate 11 12 x p
  let id ← t.extra.store.promise j
  let a ← listen {world := t} outer id
  let b ← run 5 a
  guard (complete outer b)
  return b.world

theorem checked_handler {s t : State} {r : Async.Outcome} {i} :
    dispatch s r (.checkType 20 i) = some t ↔
      ∃ e, r = .rejected (.object e) ∧ Reads .async s.world e "constructor" (.object 20) ∧
        ResourceQueue.settle s i = some t := by
  cases r with
  | fulfilled v =>
    constructor
    · intro bad; cases bad
    · rintro ⟨_,bad,_⟩; cases bad
  | rejected v =>
    cases v with
    | object e =>
      constructor
      · intro ok
        obtain ⟨_,test,pass⟩ := Assign.bind_some_iff.mp ok
        exact ⟨e,rfl,load_iff.mp (gate.mp test),pass⟩
      · rintro ⟨e',eq,hit,settled⟩
        cases eq
        exact Assign.bind_some_iff.mpr ⟨(),gate.mpr (load_iff.mpr hit),settled⟩
    | _ =>
      constructor
      · intro bad; cases bad
      · rintro ⟨_,bad,_⟩; cases bad

structure Observed (outer : Nat) (p : World) (x : V) (u : World) : Prop where
  steps : Resources.read .async x p = none ∧ ∃ j e t id a b,
            ResourcePromise.immediate 11 12 x p = some (j,t) ∧
            j ≠ e ∧ p.node j = none ∧ t.node j = some {prototype := some 11} ∧
            t.node e = some {prototype := some 12} ∧ t.extra.errorData e = true ∧
            ResourcePromise.receipt j t = some (.settled (.rejected (.object e))) ∧
            t.extra.stacks = p.extra.stacks ∧ t.extra.store.jobs.queue = p.extra.store.jobs.queue ∧
            t.extra.store.jobs.unhandled = p.extra.store.jobs.fresh :: p.extra.store.jobs.unhandled ∧
            t.extra.store.promise j = some id ∧ listen {world := t} outer id = some a ∧
            Drained a b ∧ b.executed = schedule outer ∧ b.finished = some ResourcePromise.success ∧
            b.jobs.queue = [] ∧ b.jobs.unhandled = [] ∧ b.jobs.fresh = outer+6 ∧ u = b.world

theorem observed {outer p x u} (ok : expectRejection outer p x = some u) : Observed outer p x u := by
  obtain ⟨_,gateOK,rest⟩ := Assign.bind_some_iff.mp ok
  have absent : Resources.read .async x p = none :=
    Option.isNone_iff_eq_none.mp (gate.mp gateOK)
  obtain ⟨⟨j,t⟩,f,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨id,ref,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨a,sub,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨b,jobs,rest⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨_,done,last⟩ := Assign.bind_some_iff.mp rest
  cases last
  obtain ⟨q,e,v,got,ne,free,prom,err,branded,result,slots,queue,pending⟩ :=
    ResourcePromise.wrong_receiver absent 11 12
  change ResourcePromise.immediate 11 12 x p = some (j,t) at f
  rw [f] at got
  cases got
  obtain ⟨ts,finish,empty,handled,fresh⟩ := gate.mp done
  exact ⟨absent,j,e,t,id,a,b,f,ne,free,prom,err,branded,result,slots,queue,pending,
    ref,sub,drained jobs,ts,finish,List.isEmpty_iff.mp empty,List.isEmpty_iff.mp handled,fresh,rfl⟩

end JsProof.Test262.ResourceReject
