import Test262AsyncReturnedDenied

/-!
The exact history uses both resolver pairs of each adoption. For every possible world reached from a parsed Script, even an assertion failure or a missing private brand has a finite derivation. The fuel is a property of that derivation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncReturned
open Values
open PromiseMethod (Job)

def remaining (relay : Bool) (v : Datum) (decision : Verdict) : List Job :=
  let a := callbackAdoption relay
  [entryJob relay,a.dispatch,a.resolve (result v),secondJob relay v,terminalJob relay decision]

def history (relay : Bool) (v : Datum) (decision : Verdict) : List Job :=
  let rest := remaining relay v decision
  if relay then wrapper.dispatch :: wrapper.resolve functionResult :: rest else rest

theorem follow (relay : Bool) (fn : Closure) (expected count v : Datum)
    (right : fn.invoke = .scalar v) :
    let c := make relay fn expected count
    let decision := c.judge (.scalar v) 1
    Reactions.Runs c.engine (site relay fn) (remaining relay v decision)
      (complete relay fn v decision) := by
  apply (invocation relay fn expected count v right).join
  rw [after_call]
  apply (adoption relay fn expected count v).join
  rw [after_adoption]
  apply (compared relay fn expected count v).join
  apply (reported relay fn expected count v _).join
  exact .idle (terminal relay fn v _).idle

theorem exact_history (relay : Bool) (fn : Closure) (expected count v : Datum)
    (right : fn.invoke = .scalar v) :
    let c := make relay fn expected count
    let decision := c.judge (.scalar v) 1
    c.Execution (history relay v decision) (complete relay fn v decision) := by
  refine ⟨_,(Seed.selected relay fn).launched,?_⟩
  cases relay with
  | false => exact follow false fn expected count v right
  | true => exact (through_wrapper fn expected count).join (follow true fn expected count v right)

theorem Client.Execution.budget {c : Client} {jobs : List Job} {s : State}
    (h : c.Execution jobs s) (n : Nat) :
    (∃ u, c.engine.run c.seed.ready n = some u) ↔ jobs.length ≤ n := by
  obtain ⟨_,start,ran⟩ := h
  cases Option.some.inj (start.symm.trans c.seed.launched)
  exact ran.budget n

theorem Client.Execution.replay {c : Client} {jobs : List Job} {s : State}
    (h : c.Execution jobs s) (extra : Nat) :
    c.engine.run c.seed.ready (jobs.length + extra) = some s := by
  obtain ⟨_,start,ran⟩ := h
  cases Option.some.inj (start.symm.trans c.seed.launched)
  exact ran.replay extra

theorem history_length (relay : Bool) (fn : Closure) (v : Datum) (decision : Verdict) :
    (history relay v decision).length = (Seed.selected relay fn).time := by
  cases relay <;> rfl

end JsProof.Test262.AsyncReturned
