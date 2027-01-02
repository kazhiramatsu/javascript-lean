import JModelConstructExpression

/-!
A function constructor first evaluates its entire argument list.
It converts the captured results to text only after that pass succeeds.
A throw from either phase preserves prior writes and cuts off the suffix.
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

abbrev visit := OrderedActions.run eval
abbrev convert := OrderedActions.run asText
abbrev Parts := List Values.Text
abbrev Assembly := OrderedActions.Result Scalar Objects.DynamicFunction.Source

def prepare (args : List Argument) : RunResult Objects.DynamicFunction.Source :=
  chain (visit args) fun actuals =>
  chain (convert actuals) fun parts => .done (.ok (separate parts))

theorem prepared {out : Assembly} :
    Runs machine (prepare args) s out t ↔ Prepared argument toText s args (out,t) := by
  rw [Flow.Linear.runs_iff,← DynamicFunction.converted_iff,prepare,chain,
    Flow.Linear.sequence,visit,OrderedActions.effect_eq eval_eq,DynamicFunction.converted,
    Objects.DynamicFunction.prepare]
  apply Iff.of_eq
  apply congrArg (fun op => op = some (out,t))
  apply ModuleLogic.transition rfl
  rintro ⟨status,w⟩
  cases status with
  | abrupt => rfl
  | ok values =>
    dsimp only
    rw [chain,Flow.Linear.sequence,convert,OrderedActions.effect_eq text]
    apply ModuleLogic.transition rfl
    rintro ⟨strings,z⟩
    cases strings <;> rfl

theorem stages :
    Runs machine (prepare args) s (.ok src) t ↔
    ∃ values w parts, Runs machine (visit args) s (.ok values) w ∧
      Runs machine (convert values) w (.ok parts) t ∧ separate parts = src := by
  rw [prepare,OrderedActions.success]
  constructor
  · rintro ⟨vs,w,first,rest⟩
    obtain ⟨parts,_,second,last⟩ := OrderedActions.success.mp rest
    obtain ⟨eq,rfl⟩ := Runs.done_iff.mp last
    cases eq
    exact ⟨vs,w,parts,first,second,rfl⟩
  · rintro ⟨vs,w,parts,first,second,rfl⟩
    exact ⟨vs,w,first,OrderedActions.success.mpr ⟨parts,t,second,.done⟩⟩

theorem expression_failed {xs : List Argument} {bad : Argument}
    (prefixRun : Runs machine (visit xs) s (.ok actuals) t)
    (error : Runs machine (eval bad) t (.abrupt e) u) (rest : List Argument) :
    Runs machine (prepare (xs ++ bad::rest)) s (.abrupt e) u :=
  OrderedActions.fail (OrderedActions.skip_tail eval_eq prefixRun error rest) _

theorem conversion_failed {xs : List Item} {parts : Parts}
    (prefixRun : Runs machine (convert xs) s (.ok parts) t)
    (error : Runs machine (asText a) t (.abrupt e) u) (rest : List Item) :
    Runs machine (convert (xs ++ a::rest)) s (.abrupt e) u :=
  OrderedActions.skip_tail text prefixRun error rest

theorem first_conversion (v : Scalar) (xs : List Item) :
    Runs machine (convert (.custom (.raise v)::xs)) s (.abrupt v)
      {s with calls := .raise v::s.calls} := by
  rw [Flow.Linear.runs_iff,convert,OrderedActions.effect_eq text]
  exact first_throws _ _ _

end JsProof.JSCert.Registered.FunctionMaker
