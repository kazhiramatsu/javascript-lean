import JModelConstructHost

/-!
On success, recover the two separate grammar inputs and the tokens
accepted for each. On syntax failure, identify the failing parameter
prefix or the failing body after parsing the formal names.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 900000
set_option exponentiation.threshold 4096
namespace JsProof.JSCert.Registered.FunctionMaker
open Test262 Test262.DynamicFunction
open Objects.DynamicFunction (Ordered Prepared separate)
open OrderedActions (chain)
open Flow (Runs)
open Flow.Linear (effect machine fetch fetching insist insisting)
variable {s t u z : Trace} {a b v : Item} {e y : Scalar} {m : Method} {x : String}
  {args : List Argument} {builder : Builder} {r : Creation} {f : DynamicFunction.Code}
  {actuals : List Item} {out : Returned} {src : Objects.DynamicFunction.Source}

theorem formed (ran : Runs machine (construct allow builder) s (.created f) t) :
    ∃ values w parts params statements,
      Runs machine (visit builder.args) s (.ok values) w ∧
      Runs machine (convert values) w (.ok parts) t ∧
      inner (separate parts).parameters = some params ∧ simpleNames params = some f.formals ∧
      inner (separate parts).body = some statements ∧
        DynamicFunction.body f.formals statements = some f.body := by
  cases created.mp ran with
  | normal trace parsed =>
    obtain ⟨values,w,parts,first,next,rfl⟩ := stages.mp (prepared.mpr trace)
    obtain ⟨params,statements,proof⟩ := compiled parsed
    exact ⟨values,w,parts,params,statements,first,next,proof⟩

theorem syntax_error (ran : Runs machine (construct allow builder) s .syntaxError t) :
    ∃ src ps, Runs machine (prepare builder.args) s (.ok src) t ∧
      inner src.parameters = some ps ∧
      (invalidStart ps = true ∨ ∃ names ts, simpleNames ps = some names ∧
        inner src.body = some ts ∧ invalidBody ts = true) := by
  cases created.mp ran with
  | invalid trace bad =>
    obtain ⟨ps,why⟩ := conflict bad
    exact ⟨_,ps,prepared.mpr trace,why⟩

theorem classified (ran : Runs machine (construct allow builder) s (.thrown e) t) :
    Runs machine (visit builder.args) s (.abrupt e) t ∨
      ∃ actuals u, Runs machine (visit builder.args) s (.ok actuals) u ∧
        Runs machine (convert actuals) u (.abrupt e) t := by
  cases created.mp ran with
  | failed trace =>
    cases trace with
    | argument failed => exact .inl ((OrderedActions.ordered eval_eq).mpr failed)
    | coercion args failed =>
      exact .inr ⟨_,_,(OrderedActions.ordered eval_eq).mpr args,
        (OrderedActions.ordered text).mpr failed⟩

theorem cannot_compile (ran : Runs machine (construct allow builder) s .syntaxError t) :
    ¬ ∃ f u, Runs machine (construct allow builder) s (.created f) u := by
  rintro ⟨_,_,yes⟩
  cases (Flow.Linear.runs_iff.mp ran).symm.trans (Flow.Linear.runs_iff.mp yes)

end JsProof.JSCert.Registered.FunctionMaker
