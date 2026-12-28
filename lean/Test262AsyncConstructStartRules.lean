import Test262AsyncConstruct
import Test262PromiseSpecTheorems
import Test262AsyncEdgeComplete

/-!
Dynamic construction has three entry paths. A parameter restriction
is tested by the immediate constructor error and again in the rejected
promise. An executable body either returns immediately or awaits a value
while a second request is queued.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxRecDepth 16000

namespace JsProof.Test262.AsyncConstruct
open Async (Outcome unitResult)

open AsyncGeneratorQueue (Response)
open AsyncGeneratorRequests (Buffer ended)
open Values (Datum)

def Restriction (e : Example) (f : Feature) :=
  compile e.accepted = some (.assignment f) ∧
  compile e.immediate = some (.syntaxError f) ∧
  compile e.rejected = some (.syntaxError f)

theorem attempt_iff {e f} : attempt e = some f ↔ Restriction e f := by
  constructor
  · intro ok
    obtain ⟨a,b,c,_⟩ := same_error ok
    exact ⟨a,b,c⟩
  · rintro ⟨a,b,c⟩
    rw [attempt,call_or_construct,call_or_construct,call_or_construct,a,b,c]
    dsimp only [bind,Option.bind]
    rw [AsyncEdge.allowed ⟨rfl,distinct_errors.1⟩,AsyncEdge.allowed rfl]
    rfl

inductive Initial : Program → Actor → List Op → Prop
  | syntaxFailure {e f} : Restriction e f →
      Initial (.early e)
        {queue := {issued := [0], delivered := [(0,.reject (.object 3))]},checks := [true]}
        [.alloc,.settle 0 (.rejected (.object 3)),.alloc,.on 0 .rejection,.alloc,.on 1 (.report 2)]
  | empty {c : Call} {code} : compile c.strings = some (.executable code) →
      firstStep code c.inputs = some .complete → c.first = none →
      Initial (.invoke c) {queue := {issued := [0],delivered := [(0,ended)]}}
        [.alloc,.settle 0 (.fulfilled (.object 2)),
         .alloc,.on 0 (.compare 0 1),.alloc,.on 1 (.report 2)]
  | yieldValue {c : Call} {code v test} : compile c.strings = some (.executable code) →
      firstStep code c.inputs = some (.produce v) → c.first = some test →
      Initial (.invoke c) {queue := {issued := [0,4],pending := [0,4]}}
        [.alloc,.alloc,.settle 1 (.fulfilled (.scalar v)),.on 1 .yieldValue,
         .alloc,.on 0 (.compare 0 2),.alloc,.on 2 .forward,.alloc,
         .alloc,.on 4 (.compare 4 5),.alloc,.on 5 (.report 6)]

theorem initial_iff {p a ops} : start p = some (a,ops) ↔ Initial p a ops := by
  constructor
  · intro ok
    cases p with
    | early e =>
      obtain ⟨_,attempted,h⟩ := AsyncEdge.bind_some ok
      cases h
      exact .syntaxFailure (attempt_iff.mp attempted)
    | invoke c =>
      change begin c = _ at ok
      rw [begin,call_or_construct] at ok
      obtain ⟨product,compiled,h⟩ := AsyncEdge.bind_some ok
      cases product with
      | executable code =>
        obtain ⟨step,exec,h⟩ := AsyncEdge.bind_some h
        cases test : c.first <;> rw [test] at h <;> cases step <;> cases h
        · exact .empty compiled exec test
        · exact .yieldValue compiled exec test
      | _ => cases h
  · intro h
    cases h with
    | syntaxFailure ok =>
      rw [start,attempt_iff.mpr ok]
      rfl
    | empty compiled exec test | yieldValue compiled exec test =>
      rw [start,begin,call_or_construct,compiled]
      change (firstStep _ _ >>= _) = _
      rw [exec,test]
      rfl

end JsProof.Test262.AsyncConstruct
