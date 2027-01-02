import FlowTypedSequenceDrive
import FlowClassToPrimitiveExotic
import FlowLinearOptional
import FlowTypedArrayVisits
import Test262TypedStaticGate

/-! Typed-array static methods read the source length and run the
primitive conversion in the heap left by the getter. Constructor calls
record the actual argument list before allocating or throwing. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedStaticGateComposition
open TypedStaticGate
open Objects.TypedArrays.Static (Phase End)
open TypedArrayFamily (Factory Features)
open Flow.Linear (Code machine expansion effect sequence fetch require isolate isolate_iff)
open Flow (Runs)
open DataViewFlow (Trace)
open GeneratorMeta (V)
variable {h t : Memory} {p : TypedStaticGate.Program} {c : Call} {n : Nat}
open Flow.Linear (lookup_eq continue_eq)
open Objects.ArraySearch (toLength truncate)
open Objects.Assign (lengthKey)

def convert (src : Source) (x : V) : Code Memory (Objects.Completion V) :=
  Flow.Coercion.run (Flow.Coercion.methods (coercion src)) Symbols.Constant.toPrimitive.id
    (some .number) x

theorem convert_effect (src : Source) (x : V) (h : Memory) :
    effect (convert src x) h = Objects.Conversion.Exotic.run (coercion src)
      Symbols.Constant.toPrimitive.id h (some .number) x :=
  Flow.Linear.effect_of_implements
    (Flow.Coercion.run_iff (Flow.Coercion.models machine (coercion src)) _ _ x) h

def size (src : Source) (i : Nat) : Code Memory (Objects.Completion Nat) :=
  (Flow.TypedSequence.get (hooks src) i lengthKey).bind fun
    | .typeError => .done .typeError
    | .throwValue v => .done (.throwValue v)
    | .normal x => (convert src x).bind fun
      | .typeError => .done .typeError
      | .throwValue v => .done (.throwValue v)
      | .normal (.primitive (.number n)) => .done (.normal (toLength (truncate n)))
      | _ => .blocked "non-numeric length"

theorem size_effect (src : Source) (i : Nat) (h : Memory) :
    effect (size src i) h = lengthOf src h i := by
  rw [size,sequence,Flow.TypedSequence.get_effect,lengthOf]
  apply continue_eq
  rintro ⟨result,t⟩
  cases result with
  | normal x =>
    rw [sequence,convert_effect,Objects.Outcome.bind]
    apply continue_eq
    rintro ⟨raw,u⟩
    cases raw with
    | normal v =>
      cases v with
      | primitive d => cases d <;> rfl
      | _ => rfl
    | _ => rfl
  | _ => rfl

def create (p : TypedStaticGate.Program) (i : Nat) (xs : List V) :
    Code Memory (Objects.Completion V) :=
  require (i = Id.ctor) <| .read fun h =>
    .write (emit h (.custom xs)) <|
      match p.ctor with
      | .object => Flow.Linear.emit fun t => (fresh t {prototype := some Id.customProto})
      | .throwing => Flow.Linear.emit fun t => (exception (incremented t))
      | _ => .blocked "custom constructor required"

theorem create_effect (p : TypedStaticGate.Program) (i : Nat) (xs : List V) (h : Memory) :
    effect (create p i xs) h = construct p h i xs := by
  rw [create,Flow.Linear.require_eq,construct]
  apply continue_eq
  intro _
  cases p.ctor <;> rfl

def port (p : TypedStaticGate.Program) : Flow.TypedSequence.Port TypedStaticGate.State where
  length := size p.input
  construct := create p
  put := fun _ _ _ => .blocked "failure before storing the first element"

theorem models (p : TypedStaticGate.Program) : Flow.TypedSequence.Models (port p) (ops p) :=
  ⟨size_effect p.input,create_effect p,fun _ _ _ _ => rfl⟩

end JsProof.Test262.TypedStaticGateComposition
