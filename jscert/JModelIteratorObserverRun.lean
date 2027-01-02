import JModelIteratorObserverReturn

/-!
Acquisition and release run on the same receiver. The two array checks refer to separate states, and the optional identity check concerns the exact value returned by the wrapper.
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

open IteratorObserver (Matches Equal)
abbrev Items := List Values.Datum

def acquire (c : Subject) : Code Memory Handle :=
  .read fun h =>
    insist (decide (staticRead h iterCtor (key "from") = some (.object fromId))) <|
      (IteratorProxy.acquire (proxy c) (trap c) (ops c) cfg c.proxy).bind fun w => .read fun t =>
        insist (decide (staticRead t iterCtor (key "prototype") = some (.object iterProto))) <|
          insist (!(data t).invalid) (.done w)

theorem acquire_eq (c : Subject) (h : Memory) :
    effect (acquire c) h = IteratorObserver.acquire c h := by
  rw [acquire,effect,Flow.Linear.test,sequence,IteratorProxy.acquire_eq (models c),IteratorObserver.acquire]
  apply continue_eq
  intro _
  apply continue_eq
  rintro ⟨w,t⟩
  rw [effect,Flow.Linear.test,Flow.Linear.test]
  rfl

def logCheck (c : Subject) (xs : Items) (k : Code Memory Unit) : Code Memory Unit :=
  .read fun s => insist (decide (IteratorStream.readArray s c.log =
    some (xs.map Objects.Value.primitive))) k

theorem log_iff {c : Subject} {xs : Items} {k : Code Memory Unit} {h z : Memory} :
    Ends (logCheck c xs k) h () z ↔ Matches c h xs ∧ Ends k h () z := by
  rw [logCheck,relation,Flow.Runs.read_iff,← relation,AsyncMachine.checked,decide_eq_true_eq]

def observe (c : Subject) (a b : Items) (same : Bool) : Code Memory Unit :=
  (acquire c).bind fun w => logCheck c a <|
    (leave c w).bind fun v => insist (!same || decide (c.expected.map Objects.Value.object = some v))
      (logCheck c b (.done ()))

theorem observe_eq (c : Subject) (a b : Items) (same : Bool) (h : Memory) :
    store (observe c a b same) h = IteratorObserver.observe c h a b same := by
  rw [observe,store_bind,acquire_eq,IteratorObserver.observe]
  apply continue_eq
  rintro ⟨w,t⟩
  rw [logCheck,store_read,store_test,store_bind,leave_eq]
  apply continue_eq
  intro _
  apply continue_eq
  rintro ⟨v,z⟩
  rw [store_test,logCheck,store_read,store_test]
  rfl

theorem equal_iff (c : Subject) (same : Bool) (v : V) :
    (!same || decide (c.expected.map Objects.Value.object = some v)) = true ↔ Equal c same v := by
  cases same with
  | false => exact ⟨fun _ h => (nomatch h),fun _ => rfl⟩
  | true =>
    change decide (c.expected.map Objects.Value.object = some v) = true ↔ _
    exact ⟨fun yes _ => of_decide_eq_true yes,fun eq => decide_eq_true (eq rfl)⟩

theorem observe_iff {c : Subject} {a b : Items} {same : Bool} {h z : Memory} :
    Ends (observe c a b same) h () z ↔ ∃ w t v,
      Ends (acquire c) h w t ∧ Matches c t a ∧ Ends (leave c w) t v z ∧ Equal c same v ∧ Matches c z b := by
  rw [observe,AsyncMachine.bind]
  constructor
  · rintro ⟨w,t,got,left⟩
    rw [log_iff,AsyncMachine.bind] at left
    obtain ⟨pre,v,u,ret,checks⟩ := left
    rw [AsyncMachine.checked,equal_iff,log_iff] at checks
    obtain ⟨eq,post,done⟩ := checks
    cases relation.mp done
    exact ⟨w,t,v,got,pre,ret,eq,post⟩
  · rintro ⟨w,t,v,got,pre,ret,eq,post⟩
    refine ⟨w,t,got,log_iff.mpr ⟨pre,AsyncMachine.bind.mpr ⟨v,z,ret,?_⟩⟩⟩
    rw [AsyncMachine.checked,equal_iff,log_iff]
    exact ⟨eq,post,relation.mpr .done⟩

end JsProof.JSCert.Registered.ProxyObserver
