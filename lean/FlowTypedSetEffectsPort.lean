import FlowTypedSetEffectsRewrite

/-! Re-enter the source through ordinary getter dispatch. A failed
rewrite reports the unsupported marker on its entry heap. An actual
throw preserves the freshly allocated error object. -/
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
open Flow.Linear (emit_effect onBlocked resume_effect)
open TypedSetStoreComposition (port)

def getter (i : Nat) : Hook → Code Memory (Objects.Completion V)
  | .rewrite xs x =>
      onBlocked ((assign xs).bind fun _ => .done (.normal (.primitive x)))
        (Flow.Linear.emit bad)
  | .observe j x => .read fun h =>
      let seen := h.extra.data.observations ++ [⟨j,h.extra.edits⟩]
      .write (emit h {h.extra.data with observations:=seen}) (.done (.normal (.primitive x)))
  | .cut => .read fun h =>
      if h.extra.detached then Flow.Linear.emit bad
      else
        let t := {h.extra.data with beforeCut:=some h.extra.edits}
        .write {h with extra:={h.extra with detached:=true,data:=t}} (.done (.normal .undef))
  | .mark x => .read fun h =>
      .write (emit h {h.extra.data with called:=true,after:=h.extra.detached})
        (.done (.normal (.primitive x)))
  | .fail => Flow.Linear.emit fun h => raised h (.getter i)

theorem getter_effect (i : Nat) (op : Hook) (h : Memory) :
    effect (getter i op) h = some (fire h i op) := by
  cases op with
  | rewrite xs x =>
    rw [getter,onBlocked,effect,resume_effect,sequence,assign_effect,emit_effect,fire]
    cases TypedSetEffects.assign h xs <;> rfl
  | cut =>
    rw [getter,effect,fire]
    cases h.extra.detached <;> rfl
  | _ => rfl

def dispatch (p : TypedSetEffects.Program) : Flow.OrdinaryAccess.Dispatcher State Empty Empty :=
  fun fn self args =>
    if args ≠ [] then Flow.Linear.emit bad
    else if fn = thrower ∧ self = .object first then
      Flow.Linear.emit fun h => raised h .conversion
    else if self = .object obj then
      match find p.source.getters fn with
      | some (i,op) => getter i op
      | none => Flow.Linear.emit bad
    else Flow.Linear.emit bad

theorem dispatches (p : TypedSetEffects.Program) :
    Flow.OrdinaryAccess.Dispatches machine (dispatch p) (call p) := by
  intro fn self args h result t
  rw [Flow.Linear.runs_iff]
  change _ ↔ some (call p fn self args h) = some (result,t)
  unfold dispatch call
  by_cases badArgs : args ≠ []
  · rw [ite_eq_left badArgs,ite_eq_left badArgs]; rfl
  rw [ite_eq_right badArgs,ite_eq_right badArgs]
  by_cases conversion : fn = thrower ∧ self = .object first
  · rw [ite_eq_left conversion,ite_eq_left conversion]; rfl
  rw [ite_eq_right conversion,ite_eq_right conversion]
  by_cases source : self = .object obj
  · rw [ite_eq_left source,ite_eq_left source]
    cases find p.source.getters fn with
    | none => rfl
    | some found =>
      cases found
      dsimp only
      rw [getter_effect]
  · rw [ite_eq_right source,ite_eq_right source]; rfl

def actions (p : TypedSetEffects.Program) := port (dispatch p) (hooks p) p.family

theorem models (p : TypedSetEffects.Program) :
    Flow.TypedTransfer.Models (actions p) (ops p) :=
  TypedSetStoreComposition.models (a:=hooks p) (dispatches p) p.family p.initial.length

end JsProof.Test262.TypedSetEffectsComposition
