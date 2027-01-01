import FlowTypedArrayBrandAtom

/-!
The argument plans run strictly left to right. Every successful
argument contributes exactly one value to the actual argument list
and exposes its resulting store to the next expression.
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


def arguments (args : List Atom) := Flow.Events.compile atom args

theorem arguments_eq (args : List Atom) (h : Store) :
    effect (arguments args) h = values h args := by
  unfold arguments
  induction args generalizing h with
  | nil => rfl
  | cons x rest ih =>
    rw [Flow.Events.compile,Flow.Linear.sequence,atom_eq,values]
    apply continue_eq
    rintro ⟨v,s⟩
    rw [Flow.Linear.sequence,ih]
    apply continue_eq
    rintro ⟨vs,t⟩
    rfl

theorem arguments_iff :
    Trace (arguments args) h actuals t ↔ Evaluated h args actuals t := by
  rw [Trace,trace_iff,arguments_eq,values_iff]

theorem append_args :
    Trace (arguments (args ++ more)) h actuals t ↔
      ∃ pre mid post, Trace (arguments args) h pre mid ∧
        Trace (arguments more) mid post t ∧ actuals = pre ++ post :=
  Flow.Events.trace_append

theorem length (ok : Trace (arguments args) h actuals t) : actuals.length = args.length :=
  Flow.Events.length (Flow.VM.execution_iff.mp ok)

end JsProof.Test262.TypedArrayBrandComposition
