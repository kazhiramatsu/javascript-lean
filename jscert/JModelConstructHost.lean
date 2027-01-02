import JModelConstructOperands

/-!
Consult the host after conversion and before parsing. Denial bypasses
even an unavailable grammar. Both call forms resolve the ordinary new
target only after a successful parse.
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

variable {mode : Form} {host : Host}
abbrev Parser := Objects.DynamicFunction.Source → Option Compilation

def finishWith (host : Host) (parseCode : Parser) (mode : Form)
    (src : Objects.DynamicFunction.Source) : Flow.Linear.Code Trace Creation :=
  if !host src then .done .denied
  else fetch (parseCode src) fun
    | .syntaxError => .done .syntaxError
    | .function f =>
      fetch (FunctionInstance.resolves base (target mode) DescriptorScripts.prototypeKey
        FunctionGate.proto) fun _ => .done (.created f)

theorem denied (no : host src = false) (parseCode : Parser) :
    finishWith host parseCode mode src = .done .denied := by
  rw [finishWith,no]; rfl

theorem finish_eq (host : Host) (mode : Form) (src : Objects.DynamicFunction.Source) (s : Trace) :
    effect (finishWith host DynamicFunction.compile mode src) s =
    (DynamicFunction.finish host mode src).map (fun c => (c,s)) := by
  rw [finishWith,DynamicFunction.finish]
  cases host src with
  | false => rfl
  | true =>
    cases DynamicFunction.compile src with
    | none => rfl
    | some result =>
      cases result with
      | syntaxError => rfl
      | function => rw [ordinary_target]; rfl

def construct (host : Host) (b : Builder) : Flow.Linear.Code Trace Creation :=
  (prepare b.args).bind fun
  | .abrupt e => .done (.thrown e)
  | .ok src => finishWith host DynamicFunction.compile b.mode src

theorem constructed (host : Host) (b : Builder) (s : Trace) :
    effect (construct host b) s = DynamicFunction.construct host s b := by
  have eq : effect (prepare b.args) s = DynamicFunction.converted s b.args := by
    cases hit : effect (prepare b.args) s with
    | some pair =>
      obtain ⟨c,t⟩ := pair
      exact (DynamicFunction.converted_iff.mpr (prepared.mp (Flow.Linear.runs_iff.mpr hit))).symm
    | none =>
      cases ran : DynamicFunction.converted s b.args with
      | none => rfl
      | some pair =>
        obtain ⟨c,t⟩ := pair
        have bad := Flow.Linear.runs_iff.mp (prepared.mpr (DynamicFunction.converted_iff.mp ran))
        rw [hit] at bad
        cases bad
  rw [construct,Flow.Linear.sequence,eq,DynamicFunction.construct]
  apply ModuleLogic.transition rfl
  rintro ⟨response,after⟩
  cases response with
  | abrupt => rfl
  | ok input =>
    dsimp only
    rw [finish_eq]
    cases DynamicFunction.finish host b.mode input <;> rfl

theorem created :
    Runs machine (construct allow builder) s r t ↔ Created s builder r t := by
  rw [Flow.Linear.runs_iff,constructed,construct_iff]

theorem converted_before_policy {host : Host} (ok : Runs machine (prepare builder.args) s (.ok src) t)
    (no : host src = false) : Runs machine (construct host builder) s .denied t := by
  refine Runs.bind_iff.mpr ⟨_,_,ok,?_⟩
  dsimp only
  rw [denied no]
  exact .done

theorem throw_before_policy (failure : Runs machine (prepare builder.args) s (.abrupt e) t)
    (host : Host) : Runs machine (construct host builder) s (.thrown e) t :=
  Runs.bind_iff.mpr ⟨_,_,failure,.done⟩

end JsProof.JSCert.Registered.FunctionMaker
