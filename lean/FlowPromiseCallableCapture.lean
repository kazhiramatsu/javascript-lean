import FlowLinearIsolate
import Test262PromiseCallableOrigin

/-!
The capability, native resolving pair and one-element combinator paths use
the same capture operation. The iterator path retains the sentinel until
the thenable has received both arguments. Only the selected one is bound.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.PromiseCallableComposition
open PromiseCallable
open GeneratorMeta (World)
open Objects (ObjectId)
open Flow.Linear (Code effect machine expansion fetch insist isolate)
open Flow (Runs)

structure State where
  heap : World
  ledger : PromiseMethod.World
  events : List Event := []
  remaining : Nat := 0

def snapshot (r : ObjectId × State) : Found :=
  ⟨r.2.heap,r.2.ledger,r.1,r.2.events,r.2.remaining⟩

def record (e : Event) (s : State) : State := {s with events := s.events ++ [e]}

def emit (e : Event) : Code State Unit := .read fun s => .write (record e s) (.done ())

def store (origin : Origin) (slot : Nat) (id : ObjectId) : Code State ObjectId :=
  .read fun s =>
    .write (record (.capture slot) {s with heap := PromiseCallable.bind s.heap origin id}) (.done id)

def executor : Code State ObjectId :=
  .read fun s =>
    let (id,t) := create s.heap .executor
    .write {s with heap := t} <|
      (emit .enter).bind fun _ => .done id

def providePair : Code State Unit :=
  .read fun s => insist executeConstructor.error.isNone <|
    .write (record .provide s) (.done ())

def fromExecutor : Code State ObjectId :=
  executor.bind fun id =>
    (store .executor 0 id).bind fun _ =>
      providePair.bind fun _ => (emit .resolveUndefined).bind fun _ => .done id

def native (reject : Bool) : Code State ObjectId :=
  .read fun s =>
    let pair := allocate s.heap s.ledger
    .write {s with heap := pair.functions.world, ledger := pair.ledger} <|
      (emit .enter).bind fun _ =>
        store (.resolving reject) (position reject) (pair.functions.select reject)

def subscribeOne (g : Group) : Code State Arguments :=
  .read fun s =>
    let sub := subscribe s.heap 0 g
    .write {s with heap := sub.world, remaining := s.remaining + 1} (.done sub.arguments)

def arrive (input : Thenable) : Code State Thenable :=
  .read fun s => .write (record .identity s) (.done (resolveAs input))

def select (x : Thenable) (a : Arguments) : Code State Element :=
  (emit .invokeThen).bind fun _ => fetch (invokeThen x a) .done

def closeIteration (id : ObjectId) : Code State ObjectId :=
  .read fun s => .write (record .done {s with remaining := s.remaining - 1}) (.done id)

def group (g : Group) : Code State ObjectId :=
  executor.bind fun _ =>
    providePair.bind fun _ =>
      (emit .readResolve).bind fun _ =>
        (emit .iterator).bind fun _ =>
          .read fun s => .write {s with remaining := 1} <|
            (emit .next).bind fun _ =>
              (arrive ⟨g.reject⟩).bind fun next =>
                (subscribeOne g).bind fun args =>
                  (select next args).bind fun target =>
                    (store (.element g) (position g.reject) target.id).bind closeIteration

def capture : Origin → Code State ObjectId
  | .executor => fromExecutor
  | .resolving reject => native reject
  | .element g => group g

theorem capture_eq (x : Origin) (h : World) (w : PromiseMethod.World) :
    (effect (capture x) {heap := h, ledger := w}).map snapshot = acquire h w x := by
  cases x with
  | executor | resolving => rfl
  | element g =>
    cases g with
    | all | any => rfl
    | settled b => cases b <;> rfl

theorem capture_iff (x : Origin) (h : World) (w : PromiseMethod.World)
    (i : ObjectId) (s : State) :
    Runs machine (capture x) {heap := h, ledger := w} i s ↔
      acquire h w x = some (snapshot (i,s)) := by
  rw [Flow.Linear.runs_iff,← capture_eq]
  cases effect (capture x) {heap := h, ledger := w} with
  | none => exact ⟨fun h => (by cases h),fun h => by cases h⟩
  | some r =>
    refine ⟨fun h => congrArg (Option.map snapshot) h,fun h => ?_⟩
    have eq := Option.some.inj h
    exact congrArg (fun b : Found =>
      some (b.id,State.mk b.world b.ledger b.events b.remaining)) eq

theorem always (x : Origin) (h : World) (w : PromiseMethod.World) :
    ∃ i s, Flow.VM.Trace expansion (Flow.VM.start (capture x) {heap := h, ledger := w})
        (Flow.VM.start (.done i) s) ∧ Captured h w x (snapshot (i,s)) := by
  obtain ⟨⟨heap,ledger,i,events,remaining⟩,run,post⟩ := acquire_total h w x
  exact ⟨i,⟨heap,ledger,events,remaining⟩,Flow.VM.execution_iff.mpr
    ((capture_iff _ _ _ _ _).mpr run),post⟩

end JsProof.Test262.PromiseCallableComposition
