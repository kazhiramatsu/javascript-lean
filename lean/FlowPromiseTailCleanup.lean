import FlowPromiseTailRegister
import Test262PromiseTailDispatch

/-! PromiseResolve compares constructor identity. An unequal owner creates
a native destination before registration. Recovery then adopts a fresh
child and keeps the original outcome for the eventual restore reaction. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.PromiseTailComposition
open PromiseTail
open Objects (ObjectId Key)
open PromiseMethod (Pair Job)
open Async (Outcome)
open AsyncPromiseFinally (Constructor Cause)
open Flow.Linear
open Flow.Linear.Query (eval)

def compareOwners (actual desired : Constructor) : Query.Op Bool :=
  (constructor actual).bind fun a => (constructor desired).bind fun b => .done (a == b)

theorem compare_eq (actual desired : Constructor) :
    eval (compareOwners actual desired) = (do
      let a ← owner actual
      let b ← owner desired
      return a == b) := by
  rw [compareOwners,Query.bind,constructor_eq]
  cases owner actual with
  | none => rfl
  | some =>
    dsimp only [Option.bind_eq_bind,Option.bind]
    rw [Query.bind,constructor_eq]; rfl

def coerce (family : Constructor) (id : Nat) : Task Nat :=
  .read fun s => fetch (s.core.constructorOf id) fun actual =>
    (isolate () (compareOwners actual family)).bind fun same =>
      if same.1 then .done id else ready family .cleanup (.fulfilled (.promise id))

theorem coerce_eq (family : Constructor) (id : Nat) (s : State) :
    effect (coerce family id) s = resolveFrom s family id := by
  rw [coerce,effect,Flow.Linear.lookup,resolveFrom]
  cases s.core.constructorOf id with
  | none => rfl
  | some actual =>
    dsimp only [Option.bind_eq_bind,Option.bind]
    rw [sequence,isolate_eq,Query.result,compare_eq]
    cases owner actual with
    | none => rfl
    | some a =>
      cases owner family with
      | none => rfl
      | some b =>
        dsimp only [Option.bind_eq_bind,Option.bind,Option.map,pure,Pure.pure]
        cases (a == b) with
        | true => rfl
        | false =>
          rw [ite_eq_right (by decide : ¬false = true),ready_eq]
          cases AsyncPromiseFinally.immediate s.core family .cleanup (.fulfilled (.promise id)) <;> rfl

def finallyBody (cap : Pair) (old : Outcome) (rejected : Bool) : Task Unit :=
  .read fun s => fetch s.saved fun captured =>
    .write (s.withCore (s.core.handler cap old 0)) <|
      (ready .subclass (if rejected then .reject else .resolve)
        (Async.outcome rejected Async.undef)).bind fun sub =>
        (coerce captured sub).bind fun p =>
          (subscribe p (.inherit (.recover old))).bind fun restored =>
            claim cap (.fulfilled (.promise restored.dest))

theorem finally_eq (cap : Pair) (old : Outcome) (rejected : Bool) (s : State) :
    store (finallyBody cap old rejected) s = cleanup s cap old rejected := by
  rw [finallyBody,store_read,store_fetch,cleanup]
  cases s.saved with
  | none => rfl
  | some family =>
    dsimp only [Option.bind_eq_bind,Option.bind]
    rw [store_write,store_bind,ready_eq]
    dsimp only [State.withCore]
    rcases AsyncPromiseFinally.immediate (s.core.handler cap old 0) .subclass
        (if rejected then .reject else .resolve) (Async.outcome rejected Async.undef) with
      _|⟨sub,t⟩
    · rfl
    dsimp only [Option.bind_eq_bind,Option.bind,Option.map]
    rw [store_bind,coerce_eq]
    rcases resolveFrom {s with core := t} family sub with _|⟨p,u⟩
    · rfl
    dsimp only [Option.bind_eq_bind,Option.bind]
    rw [store_bind,subscribe_eq]
    rcases register u p (.inherit (.recover old)) with _|⟨restored,v⟩
    · rfl
    dsimp only [Option.bind_eq_bind,Option.bind]
    rw [claim_eq]
    cases v.core.attempt cap (.fulfilled (.promise restored.dest)) <;> rfl

def assimilating (dest id : Nat) : Task Unit :=
  .read fun s =>
    let t := s.core.replace (s.world.log (.dispatch dest (.promise id))).issue
    .write (s.withCore t) <|
      (subscribe id (.inherit (.forward (s.world.pair dest)))).bind fun _ => .done ()

theorem assimilating_eq (dest id : Nat) (s : State) :
    store (assimilating dest id) s = assimilate s dest id := by
  let t := s.core.replace (s.world.log (.dispatch dest (.promise id))).issue
  rw [assimilating,store_read,store_write,store_bind,subscribe_eq,assimilate]
  dsimp only
  cases register (s.withCore t) id (.inherit (.forward (s.world.pair dest))) <;> rfl

end JsProof.Test262.PromiseTailComposition
