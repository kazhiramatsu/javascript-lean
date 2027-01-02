import FlowClassMatchLogDispatch

/-! Check constructor identity and use the same dispatcher throughout RegExp initialization. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpMatchOrder.OrderFlow
open Objects
open Values (Text Datum)
open Flow (Runs)
open Flow.Effect (Implements)
open Flow.Linear (machine effect sequence onBlocked resume_effect expectTrue Confirms)
open Flow.Linear.Commands (receipt)
open RegExpCursor.CursorFlow (literalFields record_effect)
open RegExpMatch.AccessFlow (check_effect path path_effect resolves)
open StringScripts (World State proto matchKey)
open StringScripts.StringFlow (Code V OutcomeCode allocate dispatch dispatch_effect fire fires)
open RegExpCoercion.CoerceFlow (native native_iff)
variable {h t : World} {l : Log} {s : Text} {c : Context} {x : Actions}

def create (c : Context) (x : Actions) (k i : ObjectId) (f : Text) :
    OutcomeCode RegExpMatchAll.Matcher :=
  if k = StringMatchIterator.ctor then
    Flow.PatternConstruction.clone (constructor c x) (constructorOps c x) i f
  else .blocked "unsupported matcher constructor"

theorem create_iff (c x k i f) :
    Implements machine (create c x k i f) (fun h => build c x h k i f) := by
  intro h out t
  dsimp only [create,build]
  by_cases same : k = StringMatchIterator.ctor
  · rw [ite_eq_left same,ite_eq_left same]
    exact Flow.PatternConstruction.clone_iff (ctor_models c x) i f
  rw [ite_eq_right same,ite_eq_right same]
  exact Implements.blocked _

def methods (c : Context) (x : Actions) : Flow.PatternClone.Methods State Empty Empty :=
  ⟨(conversions c x).conversion,handler c x,create c x⟩

theorem models (c x) : Flow.PatternClone.Models machine (methods c x) (ops c x) :=
  ⟨(converts c x).convert,handles c x,create_iff c x⟩

theorem built {k i f out} (ok : Runs machine (create c x k i f) h out t) :
    k = StringMatchIterator.ctor ∧ RegExpConstructor.Built (constructorOps c x) h i f (out,t) :=
  constructed (c := c) (x := x) ((create_iff c x k i f).mp ok)

end JsProof.Test262.RegExpMatchOrder.OrderFlow
