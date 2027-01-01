import FlowPromiseExecutorBody
import FlowPromiseSurfaceStart
import Test262PromiseFollowProvide

/-! Allocate the argument, prototype, capability executor and default
receiver in order. The constructor may return that receiver or provide
a separate pending native promise with a new resolving pair. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.PromiseFollowComposition
open PromiseFollow
open Objects (ObjectId Key)
open GeneratorMeta (Store key)
open Flow.Linear
open Flow.Linear.Query (eval)
open GeneratorMeta (objectProto)

def prepare (x : Input) : Code World Setup :=
  .read fun h =>
    let arg := x.eval h
    .write arg.world <| .read fun t =>
      let (proto,h) := t.fresh .plain {prototype := some objectProto}
      .write h <| .read fun u =>
        let (executor,h) := PromiseCallable.create u .executor
        .write h <| .read fun v =>
          let (receiver,h) := v.fresh .plain {prototype := some proto}
          .write h (.done ⟨arg.value,h,executor,receiver⟩)

theorem prepare_eq (x : Input) (h : World) :
    effect (prepare x) h = some (setup h x,(setup h x).world) := rfl

def result (s : Setup) (m : Memory) : Factory → Query.Op Ready
  | .direct d n => .done ⟨s.world,m,s.receiver,none,(Factory.direct d n).callbacks⟩
  | .wrapper fs =>
    (isolate s.world (PromiseSurfaceComposition.fresh m)).bind fun out =>
      .done ⟨out.2,out.1.tasks,out.1.promise,some out.1,fs⟩

theorem result_eq (s : Setup) (m : Memory) (f : Factory) :
    eval (result s m f) = some (returned s m f) := by
  cases f with
  | direct => rfl
  | wrapper =>
    rw [result,Query.bind,Query.run,PromiseSurfaceComposition.fresh_eq]; rfl

def execute (s : Setup) (m : Memory) (count : Nat) (f : Factory) : Query.Op Ready :=
  (PromiseExecutorComposition.construct PromiseCallable.provide).bind fun receipt =>
    insist (receipt.error.isNone && receipt.state.cells.callable) <|
      insist (early count f) <| result s m f

theorem execute_eq (s : Setup) (m : Memory) (count : Nat) (f : Factory) :
    eval (execute s m count f) = finish s m count f := by
  rw [execute,Query.bind]
  have called : eval (PromiseExecutorComposition.construct PromiseCallable.provide) =
      some PromiseCallable.executeConstructor := by
    rw [Query.eval,PromiseExecutorComposition.construct_eq]; rfl
  rw [called]
  dsimp only [Option.bind_eq_bind,Option.bind]
  change eval (insist provided (insist (early count f) (result s m f))) = _
  rw [Query.test,finish]
  change eval (insist (early count f) (result s m f)) = _
  rw [Query.test]
  cases early count f with
  | false => rfl
  | true => exact result_eq s m f

theorem provided_iff (s : Setup) (m : Memory) (count : Nat) (f : Factory) (r : Ready) :
    Flow.VM.Trace expansion (Flow.VM.start (execute s m count f) ())
      (Flow.VM.start (.done r) ()) ↔ Provided s m count f r := by
  rw [Query.trace,execute_eq,finish_iff]

end JsProof.Test262.PromiseFollowComposition
