import JModelIteratorObserverRun
import JModelIteratorObserverCreate

/-!
Borrowed return is rejected by its receiver check. In the failing case the same state is retained for every possible trap and call table, including a live logging proxy.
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

open IteratorObserver (Borrowed)
open FromClient (allocate allocated)

def borrow : Code Memory Borrowed :=
  (allocate {prototype := some root}).bind fun id =>
    (FromClient.make {} (.object id)).bind fun w => .read fun t =>
      fetch (t.node w.id) fun obj => fetch obj.prototype fun p => .done ⟨w,p⟩

theorem borrow_eq : effect borrow initial = IteratorObserver.borrow := by
  rw [borrow,sequence,allocated]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  rw [sequence,FromClient.make_eq,IteratorObserver.borrow]
  apply continue_eq
  rintro ⟨w,t⟩
  rw [effect,Flow.Linear.lookup]
  apply continue_eq
  intro obj
  rw [Flow.Linear.lookup]
  rfl

def bad (w : Borrowed) (self : ObjectId) : Code Memory Unit :=
  .read fun h =>
    insist (decide (staticRead h w.prototype returnKey = some (.object returnFn))) <|
    insist (decide (self ≠ w.owner.id)) <|
      (IteratorProxy.leave Proxies.inert (IteratorProxy.direct Proxies.inert)
        (IteratorFrom.hooks {}) root (IteratorFrom.slot w.owner (.object self))).bind fun
      | .typeError => .done ()
      | _ => .blocked "return should reject the foreign receiver"

theorem bad_eq (w : Borrowed) (self : ObjectId) (h : Memory) :
    store (bad w self) h = IteratorObserver.bad w h self := by
  rw [bad,store_read,store_test,store_test,store_bind,
    IteratorProxy.leave_eq (IteratorProxy.direct_models _),IteratorObserver.bad]
  apply continue_eq
  intro _
  apply continue_eq
  intro _
  apply continue_eq
  rintro ⟨r,t⟩
  cases r <;> rfl

theorem unchanged {w : Borrowed} {self : ObjectId} {h t : Memory}
    (ran : Ends (bad w self) h () t) :
    self ≠ w.owner.id ∧ t = h ∧ ∀ px read calls,
      Ends (IteratorProxy.leave px read calls root (IteratorFrom.slot w.owner (.object self))) h .typeError h := by
  rw [relation,store_iff,bad_eq] at ran
  obtain ⟨diff,same,_⟩ := IteratorObserver.unchanged ran
  have distinct : Objects.Value.object self ≠ .object w.owner.id := fun eq => diff (Objects.Value.object.inj eq)
  rw [IteratorFrom.slot,ite_eq_right distinct]
  exact ⟨diff,same,fun px read calls => IteratorProxy.unbranded px read calls root h⟩

def invalid (s : Setup) (xs : Items) : Code Memory Unit :=
  borrow.bind fun w =>
    (allocate {prototype := some root}).bind fun id =>
      (bad w id).bind fun _ =>
        (create s true).bind fun c =>
          (bad w c.proxy).bind fun _ => logCheck c xs (.done ())

theorem invalid_eq (s : Setup) (xs : Items) :
    store (invalid s xs) initial = IteratorObserver.invalidRun s xs := by
  rw [invalid,store_bind,borrow_eq,IteratorObserver.invalidRun]
  apply continue_eq
  rintro ⟨w,h⟩
  rw [store_bind,allocated]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  rw [store_then,bad_eq]
  apply continue_eq
  intro k
  rw [store_bind,create_eq]
  apply continue_eq
  rintro ⟨c,u⟩
  rw [store_then,bad_eq]
  apply continue_eq
  intro z
  rw [logCheck,store_read,store_test]
  rfl

theorem untouched {s : Setup} {xs : Items} {z : Memory} (ran : Ends (invalid s xs) initial () z) :
    ∃ w h c, Ends borrow initial w h ∧ Ends (create s true) (h.allocate {prototype := some root}).2 c z ∧
      c.proxy ≠ w.owner.id ∧ IteratorObserver.Matches c z xs ∧
      Ends (release c (IteratorFrom.slot w.owner (.object c.proxy))) z .typeError z := by
  rw [relation,store_iff,invalid_eq] at ran
  obtain ⟨w,h,c,got,made,diff,seen,rejected⟩ := IteratorObserver.invalid_untouched ran
  refine ⟨w,h,c,?_,?_,diff,seen,?_⟩
  · rw [relation,Flow.Linear.runs_iff,borrow_eq]; exact got
  · rw [relation,Flow.Linear.runs_iff,create_eq]; exact made
  · rw [relation,Flow.Linear.runs_iff,release_eq]; exact rejected

end JsProof.JSCert.Registered.ProxyObserver
