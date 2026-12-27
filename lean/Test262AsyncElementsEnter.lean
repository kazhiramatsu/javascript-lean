import Test262AsyncElementsRestore
import Test262ClassGeneratorLaws

/-!
Run the restored method with the original receiver. An async generator
only allocates an activation at the call. The first next starts its body,
leaving the generator executing while its return operand is awaited.
The pending update to completed is committed at the await reaction.
-/
set_option backward.match.sparseCases false
set_option Elab.async false

namespace JsProof.Test262.AsyncElements
open Values Objects Classes Classes.Generators

structure Return where
  value : Datum
  now : Store
  whenReady : Store

def Entry.enter (e : Entry) (f : Apply) (h : Store) : Option Return := do
  if e.generator then
    let (id,created) ← start h e.call
    let .suspendedStart a ← status created id | none
    guard a.body.yields.isEmpty
    let running := transition created id .executing
    let (.normal x,now) ← bodyRun f running (frame a) a.body.finish | none
    return ⟨x,now,transition now id .completed⟩
  let (.normal x,now) ← invoke f h e.call | none
  return ⟨x,now,now⟩

def Entry.Entered (e : Entry) (f : Apply) (h : Store) (r : Return) : Prop :=
  if e.generator then
    ∃ id created a,
      start h e.call = some (id,created) ∧
      status created id = some (.suspendedStart a) ∧ a.body.yields = [] ∧
      bodyRun f (transition created id .executing) (frame a) a.body.finish =
        some (.normal r.value,r.now) ∧ r.whenReady = transition r.now id .completed
  else invoke f h e.call = some (.normal r.value,r.now) ∧ r.whenReady = r.now

theorem Entry.enter_iff (e : Entry) (f : Apply) (h : Store) (r : Return) :
    e.enter f h = some r ↔ e.Entered f h r := by
  unfold enter Entered
  cases g : e.generator with
  | false =>
    simp only [Bool.false_eq_true,ite_false]
    constructor
    · intro ran
      obtain ⟨⟨c,last⟩,call,ran⟩ := bindSome ran
      cases c with
      | typeError | throwValue => cases ran
      | normal value =>
        cases ran
        exact ⟨call,rfl⟩
    · obtain ⟨v,now,ready⟩ := r
      rintro ⟨call,done⟩
      change ready = now at done
      subst ready
      rw [call]
      rfl
  | true =>
    simp only [ite_true]
    constructor
    · intro ran
      obtain ⟨⟨id,created⟩,call,ran⟩ := bindSome ran
      obtain ⟨state,atStart,ran⟩ := bindSome ran
      cases state with
      | executing | completed | suspendedYield => cases ran
      | suspendedStart a =>
        obtain ⟨clear,ran⟩ := guardSome ran
        obtain ⟨⟨c,last⟩,body,ran⟩ := bindSome ran
        cases c with
        | typeError | throwValue => cases ran
        | normal value =>
          have result : (⟨value,last,transition last id .completed⟩ : Return) = r :=
            Option.some.inj ran
          subst r
          exact ⟨id,created,a,call,atStart,List.isEmpty_iff.mp clear,body,rfl⟩
    · obtain ⟨v,now,ready⟩ := r
      rintro ⟨id,created,a,call,atStart,clear,body,done⟩
      change ready = transition now id .completed at done
      subst ready
      simp only [call,Option.bind_eq_bind,Option.bind_some,atStart,clear]
      change (bodyRun f (transition created id .executing) (frame a) a.body.finish >>= _) = _
      rw [body]
      rfl

theorem Entry.Entered.generator {e : Entry} {f : Apply} {h : Store} {r : Return}
    (ran : e.Entered f h r) (gen : e.generator = true) :
    ∃ id created a, start h e.call = some (id,created) ∧ h.node id = none ∧
      status created id = some (.suspendedStart a) ∧
      (∀ address, findSlot created address = findSlot h address) ∧
      status (transition created id .executing) id = some .executing ∧
      bodyRun f (transition created id .executing) (frame a) a.body.finish =
        some (.normal r.value,r.now) ∧ status r.whenReady id = some .completed := by
  rw [Entered,gen,ite_eq_left rfl] at ran
  obtain ⟨id,created,a,call,atStart,_,body,done⟩ := ran
  obtain ⟨_,unused,_,_,unchanged⟩ := start_unchanged call
  exact ⟨id,created,a,call,unused,atStart,unchanged,status_transition _ _ _,body,
    by rw [done,status_transition]⟩

end JsProof.Test262.AsyncElements
