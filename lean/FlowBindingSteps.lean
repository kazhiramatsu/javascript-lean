import FlowEffect
import Test262BindingCorrect

/-!
Execution plans for the destructuring profiles. Requests resume in the
current state, including the original heap, iterator cells, bindings,
assertion count and complete event history. An unsupported operation
cannot turn into an expected exception or an early end of iteration.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.BindingComposition
open Destructuring
open Flow (Runs)
open Flow.Effect (Implements)

inductive Task where
  | setup (command : Setup)
  | check (helpers : Bool) (test : Test)
  | destructure (fuel : Nat) (pattern : Pattern) (value : Destructuring.Value)
  | finish (cursor : Cursor) (prior : Except Error Unit)

abbrev Reply := Except Error Unit
abbrev Engine := Flow.System State Task Reply
abbrev Code (A : Type) := Flow.Plan State Task Reply (Except Error A)
abbrev Exact (m : Engine) (p : Code A) (a : Action A) :=
  Implements m p a.run

variable {A B : Type} {m : Engine} {p : Code A} {a : Action A}

/-- Use the primitive operation of the selected profile. -/
def atomStep (a : Action A) : Code A := .action a.run "unsupported binding operation"

def next (p : Code A) (k : A → Code B) : Code B := Flow.Effect.onSuccess p k

theorem atomic (a : Action A) : Exact m (atomStep a) a := Implements.action _ _

theorem value (v : A) : Exact m (.done (.ok v)) (pure v) :=
  Implements.done (Except.ok (ε := Error) v)

theorem unavailable : Exact (A := A) m (.blocked msg) unsupported :=
  Implements.blocked msg

theorem chain {k : A → Code B} {f : A → Action B}
    (head : Exact m p a) (rest : ∀ v, Exact m (k v) (f v)) :
    Exact m (next p k) (a >>= f) := by
  intro s r t
  rw [next,Implements.success (k := k) (next := fun v => (f v).run) head rest]
  change _ ↔ (a.bind f).run s = _
  rw [Action.bind,Flow.Effect.andThen]
  dsimp only
  cases a.run s with
  | none => rfl
  | some pair => rcases pair with ⟨_|_,_⟩ <;> rfl

/-- IteratorClose uses the result of cleanup, including a secondary
exception, and returns with all changes made by the return method. -/
def finish (c : Cursor) (prior : Reply) : Code Unit :=
  (atomStep (cleanup c)).bind fun out => .done (closeResult prior out)

theorem finish_exact (c : Cursor) (prior : Reply) :
    Exact m (finish c prior) (settle c prior) := by
  intro s r t
  rw [finish, Runs.bind_iff]
  change _ ↔ (match (cleanup c).run s with
    | none => none
    | some (out,u) => some (closeResult prior out,u)) = _
  constructor
  · rintro ⟨out,u,seen,done⟩
    rw [(atomic _).mp seen]
    obtain ⟨rfl,rfl⟩ := Runs.done_iff.mp done
    rfl
  · cases seen : (cleanup c).run s with
    | none => intro bad; cases bad
    | some pair =>
      obtain ⟨out,u⟩ := pair
      intro eq
      cases eq
      exact ⟨_,_,(atomic _).mpr seen,.done⟩

def protecting (c : Cursor) (body later : Code Unit) : Code Unit :=
  body.bind fun
    | .error e => .send (.finish c (.error e))
    | .ok () => later

abbrev Closing (m : Engine) := ∀ c r,
  Exact m (.send (.finish c r)) (settle c r)

theorem protect_exact {body later : Code Unit} {a b : Action Unit} (c : Cursor)
    (close : Closing m) (first : Exact m body a) (last : Exact m later b) :
    Exact m (protecting c body later) (protect c a b) := by
  intro s r t
  rw [protecting, Runs.bind_iff, protect]
  constructor
  · rintro ⟨out,u,seen,done⟩
    dsimp only
    rw [first.mp seen]
    cases out with
    | error e => exact (close c (.error e)).mp done
    | ok => exact last.mp done
  · dsimp only
    cases seen : a.run s with
    | none => intro bad; cases bad
    | some pair =>
      obtain ⟨out,u⟩ := pair
      cases out with
      | error e => exact fun h => ⟨_,_,first.mpr seen,(close c (.error e)).mpr h⟩
      | ok => exact fun h => ⟨_,_,first.mpr seen,last.mpr h⟩

theorem close_during_throw {c : Cursor} {s t : State} {e : Error}
    {out : Except Error Bool} (cleanupResult : (cleanup c).run s = some (out,t)) :
    Runs m (finish c (.error e)) s (.error e) t := by
  apply (finish_exact c (.error e)).mpr
  rw [settle]
  dsimp only
  rw [cleanupResult]
  rfl

end JsProof.Test262.BindingComposition
