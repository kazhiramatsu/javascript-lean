import FlowClassHomeResult

/-! Use shared exotic and ordinary ToPrimitive plans. Dispatch only the chosen method identity, the original receiver and the empty argument list. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringMethod.HomeFlow
open Objects
open StringHome
open Values (Datum Text)
open PrimitiveHome (key)
open Flow (Runs)
open Flow.Linear (machine effect sequence fetch expectTrue Confirms isolate)
open BoxedMethod.MethodFlow (fire dispatches)
open BoxedBrand (Slots)
variable {h t : StringHome.World} {i j f : Nat} {r : Ref} {s : Text}

def method (r : Ref) : Flow.Coercion.Methods Slots Empty Empty where
  get i k := Flow.OrdinaryAccess.get (fire quiet) i k (.object i) 3
  callable _ v := decide (v = .object r.id)
  call fn self args :=
    if fn = .object r.id ∧ self = .object receiver ∧ args = [] then extract r self
    else .blocked "unregistered method or receiver"

theorem models (r : Ref) : Flow.Coercion.Models machine (method r) (ops r) := by
  refine ⟨fun i k => Flow.OrdinaryAccess.get_iff (dispatches quiet) i k (.object i) 3,
    fun _ _ => rfl,?_⟩
  intro fn self args h out t
  dsimp only [method,ops]
  rw [Flow.Linear.runs_iff]
  by_cases yes : fn = .object r.id ∧ self = .object receiver ∧ args = []
  · rw [ite_eq_left yes,ite_eq_left yes,extract_effect]
  rw [ite_eq_right yes,ite_eq_right yes]
  rfl

def cast (r : Ref) (op : Operator) (x : Operand) : Code Output :=
  Flow.Coercion.run (method (x.ref r op)) Symbols.Constant.toPrimitive.id op.hint (.object receiver)

theorem cast_effect (r op x) : effect (cast r op x) (x.heap r op) = convert r op x :=
  Flow.Linear.effect_of_implements
    (Flow.Coercion.run_iff (models (x.ref r op)) _ _ _) _

end JsProof.Test262.StringMethod.HomeFlow
