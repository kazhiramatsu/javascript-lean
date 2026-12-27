import Test262AsyncElementsEnter
import Test262AsyncElementsDelivery

/-!
Common observer for a constructed class. The callback operates on the
heap returned by the class method after its pending return is committed.
A successful drain covers the complete schedule, including the implicit
Promise Resolve Thenable Job and the adoption reaction.
-/
set_option backward.match.sparseCases false
set_option Elab.async false

namespace JsProof.Test262.AsyncElements
open Values Classes Classes.WithProperties

abbrev Assertions := Store → Option Store

def inspect (expected : Datum) (assertions : Assertions) (x : Datum) (h : Store) :
    Option Store :=
  if Harness.same x expected then assertions h else none

def Entry.observe (e : Entry) (f : Apply) (h : Store) (expected : Datum)
    (assertions : Assertions) : Option Store := do
  let seen ← execute f h e.setup.tail
  let restored ← e.restore seen
  let r ← e.enter f restored
  publish (inspect expected assertions) e.generator r.value r.now r.whenReady

def Entry.Trace (e : Entry) (f : Apply) (h : Store) (expected : Datum)
    (assertions : Assertions) (final : Store) : Prop :=
  ∃ seen restored r,
    execute f h e.setup.tail = some seen ∧ e.restore seen = some restored ∧
    e.Entered f restored r ∧
    Delivery (inspect expected assertions) e.generator r.value r.now r.whenReady final

theorem Entry.observe_iff (e : Entry) (f : Apply) (h : Store) (expected : Datum)
    (assertions : Assertions) (final : Store) :
    e.observe f h expected assertions = some final ↔ e.Trace f h expected assertions final := by
  unfold observe
  constructor
  · intro ok
    obtain ⟨seen,first,ok⟩ := bindSome ok
    obtain ⟨restored,probe,ok⟩ := bindSome ok
    obtain ⟨r,call,ok⟩ := bindSome ok
    exact ⟨seen,restored,r,first,probe,(enter_iff _ _ _ _).mp call,
      (publish_iff _ _ _ _ _ _).mp ok⟩
  · rintro ⟨seen,restored,r,first,probe,call,done⟩
    rw [first]
    simp only [Option.bind_eq_bind,Option.bind_some,probe,(enter_iff _ _ _ _).mpr call]
    exact (publish_iff _ _ _ _ _ _).mpr done

theorem Entry.Trace.effects {e : Entry} {f : Apply} {h : Store} {expected : Datum}
    {assertions : Assertions} {final : Store} (ok : e.Trace f h expected assertions final) :
    ∃ seen restored r,
      Completes f h e.setup.tail seen ∧ e.Recovered seen restored ∧
      e.Entered f restored r ∧ r.value = expected ∧
      Delivery (inspect expected assertions) e.generator r.value r.now r.whenReady final ∧
      assertions r.whenReady = some final := by
  obtain ⟨seen,restored,r,first,probe,call,done⟩ := ok
  have result := (delivery_iff _ _ _ _ _ _).mp done
  have ready : (if e.generator then r.whenReady else r.now) = r.whenReady := by
    cases g : e.generator
    · rw [Entered,g,ite_eq_right Bool.false_ne_true] at call
      exact call.2.symm
    · rfl
  rw [ready,inspect] at result
  split at result
  · rename_i eq
    exact ⟨seen,restored,r,execute_sound first,recovered probe,call,
      (Harness.same_iff _ _).mp eq,done,result⟩
  · cases result

theorem Entry.Trace.deterministic {e : Entry} {f : Apply} {h : Store} {expected : Datum}
    {assertions : Assertions} {left right : Store}
    (a : e.Trace f h expected assertions left) (b : e.Trace f h expected assertions right) :
    left = right :=
  Option.some.inj (((observe_iff _ _ _ _ _ _).mpr a).symm.trans ((observe_iff _ _ _ _ _ _).mpr b))

end JsProof.Test262.AsyncElements
