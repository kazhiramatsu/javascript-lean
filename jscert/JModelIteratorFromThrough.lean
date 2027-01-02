import JModelIteratorFromTarget

/-!
Allocate the log, each getter and the result object in order. Record the access log before passing a primitive through the same wrapper protocol.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.FromClient
open Test262 Objects
open AsyncMachine (Ends relation)
open Assignment.Closing (Hooks)
open Iteration (Record)
open Flow.Linear (Code effect sequence continue_eq fetch insist emit emit_effect
  store store_iff store_read store_write store_bind store_then store_test store_fetch)
open Iteration.From (Config Handle)
open Iteration.Helper (Request)
open GeneratorMeta (V key flag)
open IteratorTrace (Memory Cell data root setLocal localValue)
open IteratorPlan (Method staticRead iterProto iterCtor)
open IteratorShape (ordinary fromId functionProto)
open IteratorStream (Source)
open IteratorFrom (initial cfg hooks slot property fn onResult)
open Keyed.Constructor (nextKey valueKey doneKey)

open IteratorFrom (Observed)

def monitored (q : Observed) : Code Memory (IteratorFrom.Env × ObjectId × ObjectId) :=
  (allocate IteratorStream.fresh).bind fun id =>
    (allocate IteratorFrom.func).bind fun a =>
    (allocate IteratorFrom.func).bind fun b =>
    (allocate {prototype := some root,properties :=
      [(doneKey,.accessor (some a) none true true),(valueKey,.accessor (some b) none true true)]}).bind
      fun i =>
        let env : IteratorFrom.Env := {users := [(a,.getter id q.doneLabel (.flag q.output.done)),
          (b,.getter id q.valueLabel q.output.value)]}
        .done (env,id,i)

theorem monitor_eq (q : Observed) :
    let a := IteratorFrom.effect q
    effect (monitored q) initial = some ((a.callback,a.log,a.result),a.heap) := rfl

def throughOne (env : IteratorFrom.Env) (v expected : V) : Code Memory Unit :=
  (target (.answer v) []).bind fun (added,subject) =>
    let merged := {env with users := added.users ++ env.users}
    (make merged subject).bind fun w => (request merged w .next []).bind fun actual =>
      insist (decide (actual = expected)) (.done ())

theorem one_eq (env : IteratorFrom.Env) (v expected : V) (h : Memory) :
    store (throughOne env v expected) h = IteratorFrom.throughOne env h v expected := by
  rw [throughOne,store_bind,target_eq]
  dsimp only [Option.bind_eq_bind,Option.bind,ConcatPlan.pack]
  rw [store_bind,make_eq,IteratorFrom.throughOne]
  apply continue_eq
  rintro ⟨w,t⟩
  rw [store_bind,request_eq]
  apply continue_eq
  rintro ⟨actual,u⟩
  rw [store_test]
  rfl

theorem exact_result {env : IteratorFrom.Env} {h : Memory} {f i : ObjectId} {v : V}
    (code : env.users.lookup f = some (.answer v)) (available : IteratorFrom.callable env h f = true) :
    Ends (IteratorWrapper.invoke (hooks env) root (some ⟨i,.object f⟩) .next) h (.normal v) h := by
  rw [relation,Flow.Linear.runs_iff,IteratorWrapper.invoke_eq]
  exact IteratorFrom.exact_result code available

def through (q : Observed) : Code Memory Unit :=
  (monitored q).bind fun (env,log,obj) =>
    (throughOne env (.object obj) (.object obj)).bind fun _ => .read fun t =>
      insist (decide (IteratorStream.readArray t log = some (q.reads.map Objects.Value.primitive))) <|
        throughOne env (.primitive q.primitive) (.primitive q.expected)

theorem through_eq (q : Observed) : store (through q) initial = IteratorFrom.through q := by
  rw [through,store_bind,monitor_eq]
  dsimp only [Option.bind_eq_bind,Option.bind]
  rw [store_then,one_eq,IteratorFrom.through]
  apply continue_eq
  intro t
  rw [store_read,store_test,one_eq]

theorem readings {q : Observed} {z : Memory} (ran : Ends (through q) initial () z) :
    let a := IteratorFrom.effect q
    ∃ t, Ends (throughOne a.callback (.object a.result) (.object a.result)) a.heap () t ∧
      IteratorStream.readArray t a.log = some (q.reads.map Objects.Value.primitive) ∧
      Ends (throughOne a.callback (.primitive q.primitive) (.primitive q.expected)) t () z := by
  rw [relation,store_iff,through_eq] at ran
  obtain ⟨t,one,seen,two⟩ := IteratorFrom.through_checks ran
  refine ⟨t,?_,seen,?_⟩
  · rw [relation,store_iff,one_eq]; exact one
  · rw [relation,store_iff,one_eq]; exact two

end JsProof.JSCert.Registered.FromClient
