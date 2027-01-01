import FlowTypedArrayBrandDispatch
import Test262TypedArrayInvocation

/-!
Resolve before evaluating arguments. Failure to access .call suppresses
all argument effects. A direct call to an undefined value preserves all
argument effects and reports the later callability failure.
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


def invokeUsing (kind : Dispatch) (r : Ref) (supply : Code Store (List V)) : Code Store Observation :=
  (resolveRef r).bind fun (seen,base) =>
    match beforeArgs kind seen with
    | some why => .done (.fail why)
    | none =>
      match seen with
      | .returned fn => supply.bind (send kind fn base)
      | .fail _ => .blocked "inconsistent callee"

def invokePlan (kind : Dispatch) (r : Ref) (args : List Atom) : Code Store Observation :=
  invokeUsing kind r (arguments args)

theorem before {why : Cause} (supply : Code Store (List V))
    (found : Trace (resolveRef r) h (event,base) h)
    (early : beforeArgs kind event = some why) :
    Trace (invokeUsing kind r supply) h (.fail why) h := by
  rw [Trace,trace_iff,invokeUsing,Flow.Linear.sequence,reference_eq,(reference_iff.mp found).1]
  dsimp only [Option.bind_eq_bind,Option.bind,pure]
  rw [early]
  rfl

theorem invoke_eq (kind : Dispatch) (r : Ref) (args : List Atom) (h : Store) :
    effect (invokePlan kind r args) h = TypedArrayBrands.invoke h kind r args := by
  rw [invokePlan,invokeUsing,Flow.Linear.sequence,reference_eq,TypedArrayBrands.invoke]
  cases r.get h with
  | none => rfl
  | some pair =>
    obtain ⟨seen,base⟩ := pair
    dsimp only [Option.bind_eq_bind,Option.bind,pure]
    cases beforeArgs kind seen with
    | some => rfl
    | none =>
      cases seen with
      | fail => rfl
      | returned fn =>
        dsimp only
        rw [Flow.Linear.sequence,arguments_eq]
        apply continue_eq
        rintro ⟨vs,last⟩
        exact send_eq kind fn base vs last

theorem invoke_iff :
    Trace (invokePlan kind r args) h event t ↔ Invocation h kind r args event t := by
  rw [Trace,trace_iff,invoke_eq,TypedArrayBrands.invoke_iff]

theorem no_arguments (absent : Trace (resolveRef r) h (.returned .undef,base) t) :
    Trace (invokePlan .call r args) h (.fail .reference) h :=
  invoke_iff.mpr (.early (reference_iff.mp absent).1 rfl)

theorem arguments_first (absent : Trace (resolveRef r) h (.returned .undef,base) h)
    (evaluated : Trace (arguments args) h actuals t) :
    Trace (invokePlan .direct r args) h (.fail .callable) t :=
  invoke_iff.mpr (.complete (reference_iff.mp absent).1 rfl (arguments_iff.mp evaluated) rfl)

theorem via_call {site : Site} {key : String} {entry : Entry} {self : V}
    (resolved : resolve site key = some entry)
    (found : Trace (resolveRef r) h (.returned (.object entry.id),base) h)
    (supplied : Trace (arguments args) h (self::actuals) t)
    (started : Trace (method self actuals entry.route) t event t) :
    Trace (invokePlan .call r args) h event t := by
  rw [Trace,trace_iff,invoke_eq]
  exact TypedArrayBrands.via_call resolved (reference_iff.mp found).1
    (arguments_iff.mp supplied) (method_iff.mp started).1

end JsProof.Test262.TypedArrayBrandComposition
