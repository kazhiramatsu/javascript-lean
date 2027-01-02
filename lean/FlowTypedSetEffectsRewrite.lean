import FlowClassOrdinarySet
import FlowTypedSetStorePort
import Test262TypedSetEffects

/-! An early source getter can assign to later source properties.
Each ordinary write sees the previous heap, including any updates of
the property descriptors on the source itself. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSetEffectsComposition
open TypedSetEffects hiding Trace
open Objects.TypedArrays (Element)
open Objects.TypedArrays.Transfer (End)
open TypedArrayFamily (Family Factory Features)
open Flow.Linear (Code machine expansion effect sequence fetch require)
open DataViewFlow (Trace)
open GeneratorMeta (V)
open Values (Datum)
open TypedSetGate.Id (first obj thrower)
open Objects.Assign (indexKey)
variable {h t : Memory} {p : TypedSetEffects.Program} {cut : Bool}
  {f : Factory} {e : Element} {z : End State}
open TypedIntrinsic (dispatch dispatches)
open Flow.Linear (effect_of_implements continue_eq)
variable {xs : List (Nat × Datum)}

def assign : List (Nat × Datum) → Code Memory Unit
  | [] => .done ()
  | (i,x)::rest => .read fun h =>
      (Flow.OrdinaryAccess.set (dispatch TypedSetEffects.reject) obj (indexKey i) (.primitive x)
        (.object obj) h.nodes.length).bind fun
          | .normal true => assign rest
          | _ => .blocked "assignment failed"

theorem assign_effect (xs : List (Nat × Datum)) (h : Memory) :
    effect (assign xs) h = (TypedSetEffects.assign h xs >>= fun t => some ((),t)) := by
  induction xs generalizing h with
  | nil => rfl
  | cons item xs ih =>
    obtain ⟨i,d⟩ := item
    rw [assign,effect,sequence,effect_of_implements (Flow.OrdinaryAccess.set_iff
      (dispatches TypedSetEffects.reject) _ _ _ _ _),TypedSetEffects.assign]
    cases Objects.set TypedSetEffects.reject h obj (indexKey i) (.primitive d) (.object obj) h.nodes.length with
    | none => rfl
    | some pair =>
      obtain ⟨r,g⟩ := pair
      cases r with
      | normal x => cases x with
        | false => rfl
        | true => exact ih g
      | _ => rfl

theorem assign_iff : Trace (assign xs) h () t ↔ Updated h xs t := by
  rw [Trace,Flow.Linear.trace_iff,assign_effect]
  have back (ok : Updated h xs t) : TypedSetEffects.assign h xs = some t := by
    induction ok with
    | done => rfl
    | next write _ rest =>
      rw [TypedSetEffects.assign,write]
      exact rest
  constructor
  · cases eq : TypedSetEffects.assign h xs with
    | none => intro bad; cases bad
    | some a => intro hit; cases hit; exact assigned eq
  · intro ok; rw [back ok]; rfl

end JsProof.Test262.TypedSetEffectsComposition
