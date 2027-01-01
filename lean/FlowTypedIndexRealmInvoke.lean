import FlowTypedIndexRealmCapture
import FlowTypedDeleteRemove
import FlowTypedCallbackWriteDefine

/-! Use any host heap, primitive hook and ordinary delete store. Calls
on detached views leave them unchanged. Definition checks the returned
Boolean and the exception constructor of the invoked intrinsic. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.TypedArrayIndexRealmComposition
open TypedArrayIndexRealm
open Objects (Descriptor Key Object Heap)
open TypedArrayIndex (Snapshot)
open TypedArrayOrdinary (Store)
open Values (Text)
open Flow.Linear (Code machine effect expansion fetch require)
open TypedArrayFamily (Factory Features visits_iff Visits)
open Objects.TypedArrays (Element)
open Flow.Linear.Query (eval)
variable {live a : Snapshot} {key : Key} {d : Descriptor} {S : Type}
open TypedArrayWrite (fromHeap fromView)
open TypedArrayIndex (Classified)

structure Env (S : Type) where
  heap : Heap S
  hook : TypedArrayWrite.Primitive S
  ordinary : Store

variable {e : Env S} {v : Values.Datum} {owner expected : Site}

def checkCall {W A : Type} (s : W) (x : Code W A) (post : A → Prop)
    [∀ v, Decidable (post v)] : Flow.Linear.Query.Op Unit :=
  (Flow.Linear.isolate s x).bind fun result => require (post result.1) (.done ())

theorem call_iff {W A : Type} {s : W} {x : Code W A} {post : A → Prop}
    [∀ v, Decidable (post v)] :
    eval (checkCall s x post) = some () ↔
    ∃ v t, Flow.VM.Trace expansion (Flow.VM.start x s) (Flow.VM.start (.done v) t) ∧ post v := by
  rw [← Flow.Linear.Query.trace,Flow.VM.execution_iff,checkCall,Flow.Runs.bind_iff]
  constructor
  · rintro ⟨⟨v,t⟩,⟨⟩,ran,last⟩
    exact ⟨v,t,Flow.VM.execution_iff.mpr (Flow.Linear.isolate_iff.mp ran).1,
      (Flow.Linear.require_iff.mp last).1⟩
  · rintro ⟨v,t,ran,accepted⟩
    exact ⟨(v,t),(),Flow.Linear.isolate_iff.mpr ⟨Flow.VM.execution_iff.mp ran,rfl⟩,
      Flow.Linear.require_iff.mpr ⟨accepted,.done⟩⟩

def put (e : Env S) (a : Snapshot) (key : Key) (v : Values.Datum) :=
  checkCall (fromHeap a e.heap) (TypedWriteComposition.indexed e.hook (fromView a) key (.primitive v))
    (fun result => result = .normal true)

theorem put_iff (off : a.record.capacity = .detached) :
    eval (put e a key v) = some () ↔ Answer live a (.put key v) := by
  rw [put,call_iff]
  constructor
  · rintro ⟨_,t,trace,rfl⟩
    have run := TypedWriteComposition.indexed_iff.mp trace (fun _ _ _ h => (.typeError,h))
    obtain ⟨i,tag,route⟩ := TypedArrayWrite.indexed_iff.mp run
    have accepted := TypedArrayWrite.setAt_iff.mpr route
    rw [TypedArrayWrite.setAt,ite_eq_left rfl] at accepted
    obtain ⟨_,_,_,cast,_⟩ := TypedArrayWrite.successful (TypedArrayWrite.put_iff.mp accepted)
    cases cast with
    | scalar raw converted =>
      cases raw
      exact .put tag converted (stored off tag converted)
  · intro ok
    cases ok with
    | put _ _ done => exact ⟨_,_,TypedWriteComposition.indexed_iff.mpr (done S e.heap e.hook),rfl⟩

def define (e : Env S) (a : Snapshot) (owner expected : Site) (key : Key) (d : Descriptor) :=
  checkCall (fromHeap a e.heap) (TypedWriteComposition.define e.hook (fromView a) key (.full d))
    (fun value => value = .normal false ∧
      errorOrigin owner (TypedArrayWrite.orThrow a.record.id value) = some expected)

theorem define_iff (off : a.record.capacity = .detached) :
    eval (define e a owner expected key d) = some () ↔
    (∃ n, Classified key (.numeric n)) ∧ Refused a owner expected key d := by
  rw [define,call_iff]
  constructor
  · rintro ⟨_,_,trace,rfl,origin⟩
    obtain ⟨n,tag,_⟩ := TypedArrayWrite.define_iff.mp (TypedWriteComposition.define_iff.mp trace)
    have same : owner = expected := Option.some.inj origin
    subst expected
    exact ⟨⟨n,tag⟩,refused off tag owner d⟩
  · rintro ⟨_,refusal⟩
    obtain ⟨run,origin⟩ := refusal S e.heap e.hook
    exact ⟨_,_,TypedWriteComposition.define_iff.mpr run,rfl,origin⟩

end JsProof.Test262.TypedArrayIndexRealmComposition
