import FlowClassRegExpStatementScope
import FlowReturnFlowCall

/-! Compose the directive and leading statement with the statement-list
    completion rule. Empty results retain the prior directive. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpStatement.StatementFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence machine fetch isolate)
open StringScripts (World getter)
open StringScripts.StringFlow (Code V allocate fire fires)
open PrimitiveHome (key)
open RegExpIterator (globalId)
open StringFlags (Realm)
open RegExpModifier (initial createRx)
open RegExpModifier.ModifierFlow (createPlan create_iff)
open RegExpContext.ContextFlow (heapCell Plan)
open Flow.Linear (Cell)
open ReturnFlowComposition (follow follow_eq)

abbrev RValue := TryFlow.Result V

def header (strict : Bool) : Code RValue :=
  if strict then .done (.normal (some (GeneratorMeta.str "use strict"))) else .done (.normal none)

theorem header_eq (strict h) : effect (header strict) h = directive strict h := by
  cases strict <;> rfl

def statement (strict : Bool) : Form → Code RValue
  | .classDecl n => (classBody strict n).bind fun _ => .done (.normal none)
  | .label _ n => .done (.normal (some (.primitive (.number (.ofNat n)))))
  | _ => .done (.normal none)

theorem statement_eq (strict a h) : effect (statement strict a) h = lead a h := by
  cases a with
  | classDecl n =>
    rw [statement,sequence,class_effect]
    rfl
  | _ => rfl

def beginBody (strict : Bool) (x : Form) := follow (header strict) (statement strict x)

def carry (strict : Bool) (x : Form) :=
  (prior x).or (if strict then some (GeneratorMeta.str "use strict") else none)

theorem begin_eq (strict x h) : effect (beginBody strict x) h =
    some (.normal (carry strict x),state h x) := by
  rw [beginBody,follow_eq (header_eq strict) (statement_eq strict x)]
  cases strict <;> cases x <;> rfl

end JsProof.Test262.RegExpStatement.StatementFlow
