import JModelIteratorObserverRead

/-!
Invoke the observer using the post-trap heap. A callable return method receives the stored proxy and zero arguments. The default result and abrupt cases use the same wrapper rule as ordinary iterators.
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

def finish (c : Subject) (i : ObjectId) (got : IteratorReturn.Result) : Action :=
  match got with
  | .normal (.object f) => .read fun h =>
    if (ops c).callable h f then complete (invoke c f (.object i) []) else .done .typeError
  | _ => IteratorProxy.finish (ops c) root i got

theorem finish_eq (c : Subject) (i : ObjectId) (got : IteratorReturn.Result) (h : Memory) :
    effect (finish c i got) h = some (Iteration.From.afterReturn (ops c) root i (got,h)) := by
  cases got with
  | normal v =>
    cases v with
    | object f =>
      rw [finish,effect,Iteration.From.afterReturn,Assignment.Closing.invoke]
      cases (ops c).callable h f with
      | false => rfl
      | true =>
        rw [ite_eq_left rfl,ite_eq_left rfl,callback]
        cases (ops c).call f (.object i) [] h with
        | mk r t => cases r <;> rfl
    | _ => exact IteratorProxy.finish_eq _ _ _ _ _
  | _ => exact IteratorProxy.finish_eq _ _ _ _ _

def release (c : Subject) : Option Record → Action
  | none => .done .typeError
  | some r => (IteratorProxy.proxyGet (proxy c) (trap c) (ops c).call
      r.iterator returnKey (.object r.iterator)).bind (finish c r.iterator)

theorem release_eq (c : Subject) (slot : Option Record) (h : Memory) :
    effect (release c slot) h = Iteration.Observed.leave (proxy c) (ops c) root h slot := by
  cases slot with
  | none => rfl
  | some r =>
    rw [release,sequence,IteratorProxy.get_eq (models c),Iteration.Observed.leave]
    apply continue_eq
    rintro ⟨got,t⟩
    exact finish_eq _ _ _ _

theorem release_iff {c : Subject} {slot : Option Record} {h z : Memory} {r : IteratorReturn.Result} :
    Ends (release c slot) h r z ↔
    Ends (IteratorProxy.leave (proxy c) (trap c) (ops c) root slot) h r z := by
  rw [relation,Flow.Linear.runs_iff,release_eq,relation,Flow.Linear.runs_iff,
    IteratorProxy.leave_eq (models c)]

def leave (c : Subject) (w : Handle) : Code Memory V :=
  .read fun h =>
    insist (decide (staticRead h w.id returnKey = some (.object returnFn))) <|
      (release c w.slot).bind fun
      | .normal v => .read fun t => insist (!(data t).invalid) (.done v)
      | _ => .blocked "observed return did not complete normally"

theorem leave_eq (c : Subject) (w : Handle) (h : Memory) :
    effect (leave c w) h = IteratorObserver.leave c h w := by
  rw [leave,effect,Flow.Linear.test,sequence,release_eq,IteratorObserver.leave]
  apply continue_eq
  intro _
  apply continue_eq
  rintro ⟨r,t⟩
  cases r with
  | normal => dsimp only; rw [effect,Flow.Linear.test]; rfl
  | _ => rfl

end JsProof.JSCert.Registered.ProxyObserver
