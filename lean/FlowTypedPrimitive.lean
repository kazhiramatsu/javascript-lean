import FlowClassToPrimitiveExotic
import FlowLinearOptional
import FlowClassLinearFallback
import ObjectOutcomeTrace
import Test262TypedPrimitive

/-! Typed-array scalar coercion first performs ToPrimitive with the
number hint. Numeric and BigInt consumers run only after normal return.
A thrown value always retains the heap at the conversion site. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
namespace JsProof.Test262.TypedPrimitiveComposition
open Flow.Linear (Code machine effect sequence continue_eq effect_of_implements)
open Objects (Heap Outcome)
open TypedPrimitive (V)
open Values (Datum)
variable {S A B : Type} {h t : Heap S} {v : V} {sym : Objects.SymbolId}
  {ops : Objects.Conversion.Operations S} {out : Objects.Completion Datum}

def raw (ops : Objects.Conversion.Operations S) (sym : Objects.SymbolId) (v : V) :
    Code (Heap S) (Objects.Completion Datum) :=
  (Flow.Coercion.run (Flow.Coercion.methods ops) sym (some .number) v).bind fun
    | .normal (.primitive d) => .done (.normal d)
    | .normal (.symbol _) | .typeError => .done .typeError
    | .throwValue e => .done (.throwValue e)
    | .normal (.object _) => .blocked "non-primitive result"

theorem raw_effect (ops : Objects.Conversion.Operations S) (sym : Objects.SymbolId)
    (v : V) (h : Heap S) :
    effect (raw ops sym v) h = TypedPrimitive.raw ops sym h v := by
  rw [raw,sequence,effect_of_implements
    (Flow.Coercion.run_iff (Flow.Coercion.models machine ops) _ _ v),TypedPrimitive.raw]
  apply continue_eq
  rintro ⟨result,t⟩
  cases result with
  | normal x => cases x <;> rfl
  | _ => rfl

theorem raw_iff : Flow.Runs machine (raw ops sym v) h out t ↔
    ∃ answer, Objects.Conversion.Exotic.Converts ops sym h (some .number) v answer ∧
      TypedPrimitive.datum answer = some (out,t) := by
  rw [Flow.Linear.runs_iff,raw_effect,TypedPrimitive.raw_iff]

def after (first : Code (Heap S) (Objects.Completion A))
    (next : A → Code (Heap S) (Objects.Completion B)) :
    Code (Heap S) (Objects.Completion B) :=
  first.bind fun
    | .normal a => next a
    | .typeError => .done .typeError
    | .throwValue thrown => .done (.throwValue thrown)

theorem after_effect {first : Code (Heap S) (Objects.Completion A)}
    {next : A → Code (Heap S) (Objects.Completion B)}
    {entry : Option (Outcome S A)} {follow : A → Heap S → Option (Outcome S B)}
    (start : effect first h = entry) (body : ∀ a u, effect (next a) u = follow a u) :
    effect (after first next) h = Outcome.after entry follow := by
  rw [after,sequence,start,Outcome.after]
  apply continue_eq
  rintro ⟨result,t⟩
  cases result with
  | normal a => exact body a t
  | _ => rfl

theorem after_throw {first : Code (Heap S) (Objects.Completion A)}
    (next : A → Code (Heap S) (Objects.Completion B)) {e : V}
    (raised : Flow.Runs machine first h (.throwValue e) t) :
    Flow.Runs machine (after first next) h (.throwValue e) t :=
  Flow.Runs.bind_iff.mpr ⟨.throwValue e,t,raised,.done⟩

end JsProof.Test262.TypedPrimitiveComposition
