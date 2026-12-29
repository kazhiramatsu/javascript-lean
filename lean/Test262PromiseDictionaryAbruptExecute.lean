import Test262PromiseDictionaryAbruptLookup
import Test262AsyncPromiseCapabilityConstructor

/-!
IfAbruptRejectPromise applies to every abrupt completion after NewPromiseCapability succeeds, including a custom resolve on the empty input. Resources are disjoint: object IDs denote JS identities, native promise slots carry resolver pairs and FIFO subscribers.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.PromiseDictionaryAbrupt
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open PromiseDictionary (Variant)
open AsyncPromiseCapability (Capability State Builder construct resolveAs)

def original := Async.Value.testError errorId

def initial (site : Site) : State :=
  let s : PromiseMethod.World := {globals:=[("error",.value original)],nextObject:=28}
  match site with
  | .callThen | .getThen => {world:=s.allocate}
  | _ => {world:=s}

def builder : Site → Builder
  | .finalResolve => .custom (.saved original) false
  | _ => .intrinsic

structure Fault where
  reason : Async.Value
  heap : Memory
  ctx : State

def throwObject (s : State) (h : Memory) : V → Option Fault
  | .object i => if i = errorId then some ⟨.testError i,h,s⟩ else none
  | _ => none

def resolveEmpty (outer : Capability) (s : State) (h : Memory) (id : ObjectId) : Option Fault := do
  let result ← (outer.resolve.invoke (.object id)).erase s
  let .abrupt reason := result.1 | none
  return ⟨reason,h,result.2⟩

def deliver (op : Variant) (s : State) (h : Memory) : Option Fault := do
  let next ← (resolveAs .intrinsic (.promise 0)).erase s
  let .normal (.promise 0) := next.1 | none
  let result ← send op h
  let .throwValue e := result.1 | none
  throwObject next.2 result.2 e

def evaluate (p : Program) (outer : Capability) (s : State) : Option Fault := do
  let x ← acquire p.site
  match x.1 with
  | .throwValue e => throwObject s x.2 e
  | .normal (.aggregate id) => resolveEmpty outer s x.2 id
  | .normal (.cast _) => deliver p.op s x.2
  | .typeError => none

structure Returned where
  id : Nat
  events : List Event
  state : State

def complete (outer : Capability) (x : Fault) : Option Returned := do
  let .promise id := outer.result | none
  let next ← (outer.reject.invoke x.reason).erase x.ctx
  let .normal () := next.1 | none
  return ⟨id,x.heap.extra,next.2⟩

def start (p : Program) : Option Returned := do
  let r ← (construct (builder p.site)).erase (initial p.site)
  complete r.1 (← evaluate p r.1 r.2)

def actions (id : Nat) : Site → List AsyncPromiseCapability.Action
  | .finalResolve => [.create id,.enter id,.throws id (.object 28) original,.reject id original original]
  | .callThen | .getThen => [.cast 0]
  | _ => []

def rejected (x : Returned) : Bool :=
  match x.state.world.tasks.lookup x.id with
  | some (.settled (.rejected v)) => v.same original
  | _ => false

theorem rejected_iff {x : Returned} : rejected x = true ↔
    x.state.world.tasks.lookup x.id = some (.settled (.rejected original)) := by
  unfold rejected
  cases x.state.world.tasks.lookup x.id with
  | none => exact ⟨nofun,nofun⟩
  | some y =>
    cases y with
    | pending _ => exact ⟨nofun,nofun⟩
    | settled r =>
      cases r with
      | fulfilled _ => exact ⟨nofun,nofun⟩
      | rejected v =>
        constructor
        · intro h
          have equal := (Async.Value.same_iff v original).mp h
          rw [equal]
        · intro h
          cases h
          exact (Async.Value.same_iff _ _).mpr rfl

theorem first_error {p : Program} {o : Capability} {s h} (thrown :
    acquire p.site = some (.throwValue (.object errorId),h)) :
    evaluate p o s = some ⟨original,h,s⟩ := by
  unfold evaluate
  rw [thrown]
  rfl

theorem empty_resolve_throws (s : State) (cap : PromiseMethod.Pair) (h : Memory) (id : Nat) :
    resolveEmpty (AsyncPromiseCapability.supplied cap (.saved original) false) s h id =
      some ⟨original,h,{s with actions:=s.actions ++ [.throws cap.dest (.object id) original]}⟩ := rfl

def Steps (p : Program) (out : Returned) : Prop :=
  ∃ c s x, (construct (builder p.site)).erase (initial p.site) = some (c,s) ∧
    PromiseMethod.Segment (initial p.site).world s.world ∧ evaluate p c s = some x ∧
    complete c x = some out ∧ PromiseMethod.Segment x.ctx.world out.state.world

theorem complete_effect {o : Capability} {x : Fault} {out : Returned}
    (ok : complete o x = some out) :
    PromiseMethod.Segment x.ctx.world out.state.world := by
  unfold complete at ok
  cases res : o.result <;> rw [res] at ok <;> try cases ok
  obtain ⟨r,t,ok⟩ := Async.bind_some ok
  obtain ⟨compl,after⟩ := r
  have changeWorld := AsyncPromiseCapability.Flow.preserved t
  cases compl with
  | normal v =>
    cases v
    cases ok
    exact changeWorld.1
  | abrupt _ => cases ok

theorem steps {p : Program} {out : Returned} (ok : start p = some out) : Steps p out := by
  unfold start at ok
  obtain ⟨⟨c,s⟩,made,ok⟩ := Async.bind_some ok
  obtain ⟨x,ran,done⟩ := Async.bind_some ok
  exact ⟨c,s,x,made,(AsyncPromiseCapability.Flow.preserved made).1,ran,done,complete_effect done⟩
end JsProof.Test262.PromiseDictionaryAbrupt
