import FlowClassBoxFunctions
import FlowClassToPrimitiveExotic
import FlowClassFieldCapture

/-! Data-only method lookup and ToPropertyKey over a replaceable
    invocation plan. Convert the primitive after the call returns,
    preserving symbol identity and the post-call heap. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Test262.ObjectBox.BoxFlow
open Objects
open GeneratorMeta (V key str num flag)
open Flow.Linear (emit effect machine effect_of_implements sequence fetch insist lookup test)

open Flow.Effect (Implements)
open Flow.ObjectEffect (next)
open Flow.Coercion (Methods Models)

abbrev Ops := Conversion.Operations State
abbrev MethodsPlan := Methods State Empty Empty

def method (id : ObjectId) (k : Key) : Code (Objects.Completion V) :=
  (load id k).bind fun v => .done (.normal v)

theorem method_iff (id k) :
    Implements machine (method id k)
      (fun h => do return (.normal (← ObjectBox.read h id k),h)) := by
  intro h a t
  rw [Flow.Linear.runs_iff,method,sequence,load_effect]
  dsimp only
  cases ObjectBox.read h id k <;> rfl

def property (m : MethodsPlan) (v : V) : Code (Objects.Completion Key) :=
  next (Flow.Coercion.run m 11 (some .string) v) fun
    | .symbol id => .done (.normal (.symbol id))
    | p => fetch (ObjectBox.text p) fun s => .done (.normal (.string s))

variable {m : MethodsPlan} {ops : Ops}

theorem property_iff (ok : Models machine m ops) (v) :
    Implements machine (property m v) (fun h => CompoundAccess.toKey ops h v) := by
  unfold property CompoundAccess.toKey
  apply Flow.ObjectEffect.chain (Flow.Coercion.run_iff ok 11 (some .string) v)
  intro p h a t
  rw [Flow.Linear.runs_iff]
  cases p with
  | symbol id => rfl
  | object id =>
    dsimp only
    cases ObjectBox.text (.object id) <;> rfl
  | primitive d =>
    dsimp only
    cases ObjectBox.text (.primitive d) <;> rfl

def computed (m : MethodsPlan) : V → Code (Objects.Completion Key)
  | .symbol id => .done (.normal (.symbol id))
  | .primitive (.text s) => .done (.normal (.string s))
  | p => property m p

theorem computed_iff (ok : Models machine m ops) :
    Flow.FieldSchedule.Converts machine (computed m) (CompoundAccess.hooks ops) := by
  intro v
  cases v with
  | symbol => exact Implements.done _
  | primitive d =>
    cases d with
    | text => exact Implements.done _
    | _ => exact property_iff ok _
  | object => exact property_iff ok _

end JsProof.Test262.ObjectBox.BoxFlow
