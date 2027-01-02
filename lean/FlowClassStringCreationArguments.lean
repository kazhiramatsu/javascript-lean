import FlowClassStringCreationDispatch
import FlowClassStringArguments
import Test262StringCreation

/-! Evaluate the constructor input. Immediate bodies first allocate their closure and optionally allocate an array literal. Distinguish empty eval from an omitted argument. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringCreation.CreationFlow
open Objects
open Flow.Linear (effect sequence machine fetch insist effect_of_implements)
open Flow.Linear.Gate (receiving allow given found)
open Flow.Linear.Query (Reads)
open Flow.Linear.Commands (receipt)
open PrimitiveHome (key)
open StringScripts (World State proto)
open StringScripts.StringFlow (V Code OutcomeCode fire fires primitive primitive_effect
  allocate object get get_effect)
open StringCalls.ArgumentFlow (methods models input input_effect)
open Objects.Strings.Creation (Input)
open Values (Text Datum)

def closure (body : Option (List Datum)) : Code V :=
  (allocate (proto 34)).bind fun _ =>
  match body with
  | none => .done .undef
  | some ds => fetch (Arrays.literal (some 1) (ds.map (fun d => some (.primitive d)))) object

theorem closure_effect (body h) : effect (closure body) h = immediate h body := by
  cases body with
  | none => rfl
  | some ds =>
    dsimp only [closure,immediate,allocate,Flow.Linear.emit,sequence,effect,
      Option.bind_eq_bind,Option.bind_some]
    cases Arrays.literal (some 1) (ds.map (fun d => some (.primitive d))) <;> rfl

def supplied (job : Code V) : Code Input :=
  job.bind fun v => .done (.supplied v none)

theorem supplied_effect (job h) :
    effect (supplied job) h = (effect job h).map present := by
  rw [supplied,sequence]
  cases effect job h <;> rfl

def prepare : Argument → Code Input
  | .missing => .done .missing
  | .value d => .done (.supplied (.primitive d) none)
  | .symbol d => (primitive (.symbol (d.map Datum.text))).bind fun s => .done (.supplied s d)
  | .emptyObject => supplied (object (proto 0))
  | .array xs => supplied (input (.list xs))
  | .immediate body => supplied (closure body)
  | .emptyEval => .done (.supplied .undef none)

theorem argument_effect (arg h) : effect (prepare arg) h = argument h arg := by
  cases arg with
  | symbol d =>
    rw [prepare,argument]
    apply receiving (primitive_effect _ h)
    intros
    rfl
  | array xs =>
    rw [prepare,supplied_effect,input_effect]
    rfl
  | immediate body => rw [prepare,supplied_effect,closure_effect];rfl
  | _ => rfl

end JsProof.Test262.StringCreation.CreationFlow
