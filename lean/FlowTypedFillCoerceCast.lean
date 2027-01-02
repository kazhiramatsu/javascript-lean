import FlowTypedInputBigPort
import Test262TypedFillCoerceCast

/-! A shared scalar conversion used by set and fill. Preserve both
exception kinds, including the case with no supported conversion. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
namespace JsProof.Test262.TypedFillCoerceComposition
open Flow.Linear (Code effect sequence fetch)
open Values (Datum)
open TypedArrayFamily (Family)
open TypedSetGate (isBig)
open TypedArrayBigConversionComposition (primitive)
open TypedInputBigComposition (primitive_effect)
open DataViewFlow (Trace)
variable {W : Type} {k : Family} {x : Datum} {v : TypedFillCoerce.Result} {s t : W}

def convert (k : Family) (x : Datum) : Code W TypedFillCoerce.Result :=
  if isBig k then
    (primitive (.primitive x)).bind fun
      | .value z => .done (.normal (.big z))
      | .typeError => .done .wrongType
      | .syntaxError => .done .invalidSyntax
      | _ => .blocked "unsupported integer input"
  else
    fetch (TypedArrayWrite.scalar false x) fun
      | .normal y => .done (.normal y)
      | .typeError => .done .wrongType
      | _ => .blocked "unsupported number input"

theorem convert_effect (k : Family) (x : Datum) (s : W) :
    effect (convert k x) s = (TypedFillCoerce.cast k x).map (fun y => (y,s)) := by
  unfold convert TypedFillCoerce.cast
  by_cases big : isBig k = true
  · rw [ite_eq_left big,ite_eq_left big,sequence,primitive_effect]
    cases BigIntConversion.toBigInt (.primitive x) with
    | none => rfl
    | some result => cases result <;> rfl
  · rw [ite_eq_right big,ite_eq_right big]
    cases TypedArrayWrite.scalar false x with
    | none => rfl
    | some result => cases result <;> rfl

theorem convert_iff :
    Trace (convert k x) s v t ↔ TypedFillCoerce.cast k x = some v ∧ s = t := by
  rw [Trace,Flow.Linear.trace_iff,convert_effect]
  cases TypedFillCoerce.cast k x with
  | none => exact ⟨fun no => (nomatch no),fun no => nomatch no.1⟩
  | some result => rw [Option.map_some,Option.some.injEq,Option.some.injEq,Prod.mk.injEq]

end JsProof.Test262.TypedFillCoerceComposition
