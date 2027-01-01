import FlowAsyncForWritePorts

/-! Evaluate each declaration first. Preserve the outer arguments value
    before installing the local slot and evaluating the iterable. The
    launch sees the single element extracted from the resulting heap. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncForWriteComposition
open AsyncForWrite (World Job Exit)
open Destructuring (State)
open Flow (Runs)

open AsyncForWrite (Input allowed enter payload protocol)
open BindingComposition (atomStep atomic)

def declarations (p : AsyncForWrite.Program) : BindingComposition.Code Unit :=
  AssignmentComposition.many (fun x => atomStep (Destructuring.Write.declaration x)) p.loop.setup

def feed (strict helpers : Bool) (p : AsyncForWrite.Program) (k : Input → Code Unit) : Code Unit :=
  select (guard (allowed p strict helpers)) fun _ =>
    assign (Destructuring.Write.begin p.loop) (declarations p) fun
      | .error _, _ => .blocked "declaration failed"
      | .ok (), s => assign (enter p.argumentsSlot s)
        (atomStep (Destructuring.expression "" p.loop.argument)) fun
          | .error _, _ => .blocked "iterable evaluation failed"
          | .ok array, d =>
            select (guard (Destructuring.global d "iterCount" = some (.num 0))) fun _ =>
              select (payload d array) fun v =>
                k ⟨v,d,Destructuring.global s "arguments"⟩

variable {m : System} {strict helpers : Bool} {p : AsyncForWrite.Program}

theorem nested {A B C : Type} {a : Option A} {f : A → Option B} {g : B → Option C} :
    ((a >>= f) >>= g) = (a >>= fun x => f x >>= g) := by
  cases a <;> rfl

theorem Installed.feed (fit : Installed m) {k : Input → Code Unit} {f : Input → Option World}
    (ok : ∀ x, Implements m (k x) (f x)) :
    Implements m (feed strict helpers p k) (AsyncForWrite.initial p strict helpers >>= f) := by
  rw [AsyncForWriteComposition.feed,AsyncForWrite.initial,nested]
  apply Implements.select
  intro _
  rw [nested]
  apply fit.assign (AssignmentComposition.many_exact (fun _ => atomic _) _)
  intro r s
  cases r with
  | error => exact Implements.blocked
  | ok =>
    dsimp only
    rw [nested]
    apply fit.assign (atomic _)
    intro result d
    cases result with
    | error => exact Implements.blocked
    | ok array =>
      dsimp only
      rw [nested]
      apply Implements.select
      intro _
      rw [nested]
      apply Implements.select
      exact fun _ => ok _

def launch (strict helpers : Bool) (p : AsyncForWrite.Program) :=
  feed strict helpers p fun x =>
    let q := protocol p x.value
    generator q ⟨x,AsyncGen.fresh q,.waiting⟩ (AsyncGenComposition.start q.form)

theorem Installed.launch (fit : Installed m) :
    Implements m (launch strict helpers p) (AsyncForWrite.launch strict helpers p) := by
  rw [AsyncForWriteComposition.launch,AsyncForWrite.launch]
  apply fit.feed
  intro x
  exact fit.generator _ _ (AsyncGenComposition.start_exact (protocol p x.value))

end JsProof.Test262.AsyncForWriteComposition
