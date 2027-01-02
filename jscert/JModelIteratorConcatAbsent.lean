import JModelIteratorConcatFailure

/-!
After a successful yield the VM inspects the saved iterator record. A missing, null or undefined return method permits completion without forwarding a call to that iterator.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.ConcatSteps
open Test262 Objects
open GeneratorMeta (V)
open IteratorPlan (Binding staticRead)
open IteratorTrace (Memory Response data root setLocal localValue helperProto reserve)
open IteratorBox.Driver (Actions core byRequest property)
open IteratorConcat (Session initial installed)
open Iteration.Helper (Request phase)
open AsyncMachine (Ends relation)
open Flow.Linear (Code effect sequence continue_eq fetch insist emit emit_effect
  store store_iff store_read store_write store_bind store_then store_test store_fetch
  isolate isolate_eq update update_eq)
open IteratorConcatSteps (Trial Counts Observations Extra Closing actions arguments setup
  matchesExpected current withCount shared)
open IteratorFrom (ObjectResult)
open GeneratorMeta (key)
open ConcatClient (begin begin_eq ask store_ask effect_ask each each_eq)


open IteratorConcatSteps (atYield noMethod opened)

def exercise (a : Actions) (s : Session) (x : Closing) : Code Memory Unit :=
  (ask a s .next).bind fun
    | (b,.normal _) => .read fun t =>
      fetch (atYield t) fun r =>
        insist (noMethod (phase t .executing) r.iterator) <|
          (ask a b .leave).bind fun reply => .read fun z =>
            insist (matchesExpected (reply.2,z) x.output) <|
              match reply.2 with
              | .normal v => .write (setLocal z x.result false v) (.done ())
              | _ => .blocked "return did not complete normally"
    | _ => .blocked "next did not complete normally"

theorem exercise_eq (a : Actions) (s : Session) (x : Closing) (h : Memory) :
    store (exercise a s x) h = IteratorConcatSteps.exercise a s h x := by
  rw [exercise,store_ask,IteratorConcatSteps.exercise]
  apply continue_eq
  rintro ⟨b,v,t⟩
  cases v with
  | normal v =>
    dsimp only
    rw [store_read,store_fetch]
    apply continue_eq
    intro r
    rw [store_test,store_ask]
    apply continue_eq
    rintro ⟨⟩
    apply continue_eq
    rintro ⟨c,w,z⟩
    rw [store_read,store_test]
    apply continue_eq
    rintro ⟨⟩
    cases w <;> rfl
  | _ => rfl

theorem no_forwarding {a : Actions} {s : Session} {x : Closing}
    {h z : Memory} (ran : Ends (exercise a s x) h () z) :
    ∃ b v t c id u, IteratorConcat.Asked a s h .next b (.normal v,t) ∧
      IteratorConcat.Asked a b t .leave c (.normal (.object id),u) ∧
      IteratorResult.Created (phase t .completed) root .undef true id u ∧
      matchesExpected (.normal (.object id),u) x.output = true ∧
      z = setLocal u x.result false (.object id) := by
  have ok := store_iff.mp (relation.mp ran)
  rw [exercise_eq] at ok
  exact IteratorConcatSteps.exercised ok

def without (fn : ObjectId) (x : Closing) : Code Memory Unit :=
  .read fun h =>
    let (i,t) := opened h fn x.field
    let a := IteratorInner.extend IteratorInner.methodEffects (IteratorConcat.actions t)
    .write t.heap <| (begin a [.object i]).bind fun s => .read fun u =>
      let b := setLocal u x.name false (.object s.id)
      .write b <| insist (decide (localValue b x.name = some (.object s.id))) (exercise a s x)

theorem without_eq (fn : ObjectId) (x : Closing) (h : Memory) :
    store (without fn x) h = IteratorConcatSteps.without fn h x := by
  rw [without,store_read,store_write,store_bind,begin_eq,IteratorConcatSteps.without]
  dsimp only
  apply continue_eq
  rintro ⟨s,u⟩
  rw [store_read,store_write,store_test,exercise_eq]

end JsProof.JSCert.Registered.ConcatSteps
