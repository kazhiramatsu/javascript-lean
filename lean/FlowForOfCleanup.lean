import FlowAnnexEvalCells
import Test262ForOfProtocol

/-!
An IteratorClose instruction separates GetMethod from Call. The lookup
can fail or mutate the store. Only a callable return advances to Call.
A pending throw keeps its identity while both actions keep their effects.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ForOfComposition
open Flow.Linear
open AnnexEvalComposition (Trace)
open ForOf (Exit Fault ReturnMethod ReturnResult Cleanup)
variable {S : Type} {s t : S} {e r : Exit}


structure Closing (S : Type) where
  get : Code S ReturnMethod
  call : Code S ReturnResult

structure Implements (driver : Closing S) (c : Cleanup S) : Prop where
  get : ∀ s, effect driver.get s = some (c.get s)
  call : ∀ s, effect driver.call s = some (c.call s)

def close (driver : Closing S) (pending : Exit) : Code S Exit :=
  driver.get.bind fun
    | .absent => .done pending
    | .getterThrows err => .done (ForOf.prefer pending err)
    | .nonCallable => .done (ForOf.prefer pending .typeError)
    | .callable => driver.call.bind fun x => .done (ForOf.resolve pending x)

variable {driver : Closing S} {c : Cleanup S}

theorem close_eq (model : Implements driver c) (pending : Exit) (s : S) :
    effect (close driver pending) s = some (c.close pending s) := by
  rw [close,sequence,model.get,Cleanup.close]
  obtain ⟨method,t⟩ := c.get s
  cases method with
  | callable =>
    dsimp only [Bind.bind,Option.bind]
    rw [sequence,model.call]
    rfl
  | _ => rfl

theorem close_iff (model : Implements driver c) :
    Trace (close driver e) s r t ↔ c.close e s = (r,t) := by
  rw [Trace,trace_iff,close_eq model,Option.some.injEq]

theorem pending_throw (model : Implements driver c) (err : Fault)
    (tr : Trace (close driver (.raised err)) s r t) : r = .raised err := by
  have eq := (close_iff model).mp tr
  rw [ForOf.pending_throw] at eq
  exact (Prod.mk.inj eq).1.symm

end JsProof.Test262.ForOfComposition
