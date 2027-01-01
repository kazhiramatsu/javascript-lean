import FlowTypedArrayBrandInvoke
import Test262TypedArrayBrand

/-!
Statements evaluate the expected value in the state left by the
observed expression. An unexpected exception blocks a SameValue check,
and an unexpected normal result blocks assert.throws.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TypedArrayBrandComposition
open Objects Flow.Linear TypedArrayBrands
open DataViewFlow (Trace scriptPlan allocate buffer assignName)
variable {h t u : Store} {args more : List Atom} {actuals : List V} {v base : V}
  {r : Ref} {kind : Dispatch} {probe : Probe} {event : Observation}
  {s : Statement} {out : Option Observation} {xs ys p : TypedArrayBrands.Program}
  {es : List Observation} {strict : Bool}


def observe : Probe → Code Store Observation
  | .read r => (resolveRef r).bind fun pair => .done pair.1
  | .typeOf r => (resolveRef r).bind fun pair =>
      match pair.1 with
      | .fail why => .done (.fail why)
      | .returned v => .read fun h => .done (.returned (string (typeName h v)))
  | .invoke kind r args => invokePlan kind r args

theorem observe_eq (probe : Probe) (h : Store) :
    effect (observe probe) h = probe.eval h := by
  cases probe with
  | invoke => exact invoke_eq _ _ _ _
  | read r | typeOf r =>
    rw [observe,Flow.Linear.sequence,reference_eq,Probe.eval]
    cases r.get h with
    | none => rfl
    | some pair => obtain ⟨seen,base⟩ := pair; cases seen <;> rfl

theorem observe_iff :
    Trace (observe probe) h event t ↔ Observes h probe event t := by
  rw [Trace,trace_iff,observe_eq,observes_iff]

def statement : Statement → Code Store (Option Observation)
  | .bind name init => (declare name init).bind fun _ => .done none
  | .throws actual => (observe actual).bind fun result =>
      match result with
      | .fail why => .done (some (.fail why))
      | .returned _ => .blocked "expected TypeError"
  | .same actual expected => (observe actual).bind fun result =>
      match result with
      | .fail _ => .blocked "unexpected TypeError"
      | .returned v => (atom expected).bind fun expectedValue =>
          insist (Properties.same v expectedValue) (.done (some (.returned v)))

theorem statement_eq (s : Statement) (h : Store) :
    effect (statement s) h = step h s := by
  cases s with
  | bind name init =>
    rw [statement,resume,declare_eq,step]
    by_cases fresh : h.lookup name = none
    · simp only [guard,ite_eq_left fresh,Option.bind_eq_bind,pure,Option.bind]
      cases init.eval h with
      | none => rfl
      | some r => cases r; rfl
    · rw [guard,ite_eq_right fresh]
      rfl
  | throws actual =>
    rw [statement,Flow.Linear.sequence,observe_eq,step]
    apply continue_eq
    rintro ⟨seen,t⟩
    cases seen <;> rfl
  | same actual expected =>
    rw [statement,Flow.Linear.sequence,observe_eq,step]
    apply continue_eq
    rintro ⟨seen,t⟩
    cases seen with
    | fail => rfl
    | returned v =>
      dsimp only
      rw [Flow.Linear.sequence,atom_eq]
      apply continue_eq
      rintro ⟨x,u⟩
      rw [Flow.Linear.test]
      rfl

theorem statement_iff :
    Trace (statement s) h out t ↔ Step h s out t := by
  rw [Trace,trace_iff,statement_eq,step_iff]

end JsProof.Test262.TypedArrayBrandComposition
