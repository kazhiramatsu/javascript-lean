import JModelIteratorObserverRead
import JModelIteratorPropertyAccess
import JModelIteratorFromTarget

/-!
Read the original own return method before installing an observer function through ordinary Set. The recorded state includes the fresh method and the receiver property update.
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

open FromClient (allocate allocated)

def install (target original : ObjectId) : Code Memory (Option ObjectId) :=
  .read fun h =>
    insist (decide (staticRead h target returnKey = some (.object original))) <|
      (allocate func).bind fun id =>
        (IteratorProperty.assign (IteratorFrom.call {}) target returnKey (.object id)).bind fun
        | .normal true => .done (some id)
        | _ => .blocked "could not install return observer"

theorem install_eq (target original : ObjectId) (h : Memory) :
    effect (install target original) h = IteratorObserver.install h target original := by
  rw [install,effect,Flow.Linear.test,IteratorObserver.install]
  apply continue_eq
  intro _
  rw [sequence,allocated]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  rw [sequence,IteratorProperty.assign_eq]
  apply continue_eq
  rintro ⟨r,z⟩
  cases r with
  | normal b => cases b <;> rfl
  | _ => rfl

theorem installed {h z : Memory} {target original : ObjectId} {id : Option ObjectId}
    (ran : Ends (install target original) h id z) :
    Get (IteratorFrom.call {}) h target returnKey (.object target) h.nodes.length
      (.normal (.object original),h) ∧
    ∃ f t, id = some f ∧ Ends (allocate func) h f t ∧
      Ends (IteratorProperty.assign (IteratorFrom.call {}) target returnKey (.object f))
        t (.normal true) z := by
  rw [relation,Flow.Linear.runs_iff,install_eq] at ran
  obtain ⟨got,f,t,hid,made,set⟩ := IteratorObserver.installed ran
  refine ⟨got,f,t,hid,?_,IteratorProperty.assigned.mpr set⟩
  rw [relation,Flow.Linear.runs_iff,allocated,made]

def replacement (setup : Setup) (target original : ObjectId) : Code Memory (Option ObjectId) :=
  match setup.callName with
  | none => .done none
  | some _ => install target original

theorem replace_eq (setup : Setup) (target original : ObjectId) (h : Memory) :
    effect (replacement setup target original) h = (match setup.callName with
      | none => some (none,h)
      | some _ => IteratorObserver.install h target original) := by
  rw [replacement]
  cases setup.callName with
  | none => rfl
  | some _ => exact install_eq _ _ _

end JsProof.JSCert.Registered.ProxyObserver
