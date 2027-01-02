import FlowResizeMapSpeciesBody

/-! Distinguish the signed BigInt check from its unsigned fallback.
Conversion of a collected argument is separate from choosing the
typed zero returned by the callback. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ResizeMapSpecies
open IteratorResize (Buffer Region span extent)
open Objects.TypedArrays (Witness Element)
open Objects.TypedArrays.Window (Span)
open Objects.DataViews (Bytes zeros)
open Objects.Resizable (Block)
open Flow.Linear (Code machine effect require require_iff isolate)
open Flow (Runs)
open DataViewFlow (Trace)
open GeneratorMeta (V)
open IteratorResizeCallback (concrete normalize emitted)
open TypedRABMapSpecies (Scenario Memory callback initial load event shape)
open Objects.ArrayCallback (Trail)
open TypedArrayResize (format)
open Flow.Callback.Typed (Supports)
variable {e : Element} {le big d : Bool} {r : Scenario}
  {b t : Block} {i : Nat} {out : Trail TypedRABMapSpecies.State} {v : V}
open TypedRABMapSpecies (response collect)
open Flow.Linear.Query (eval)
open Flow.Linear (fetch continue_eq)
open GeneratorMeta (World)
open ResizeAccess (test)

def responsePlan (w : World) : Code Unit V :=
  (test w "BigInt64Array").bind fun hit =>
    if hit then .done (emitted true 0)
    else (test w "BigUint64Array").bind fun m => .done (emitted m 0)

theorem response_eq (w : World) : eval (responsePlan w) = response w := by
  rw [responsePlan,response,Flow.Linear.Query.bind,test,Flow.Linear.Query.lookup]
  cases a : w.read "BigInt64Array" with
  | none => rfl
  | some x =>
    cases x with
    | primitive | symbol => rfl
    | object id =>
      dsimp only [Bind.bind, Option.bind]
      rw [Flow.Linear.Query.read]
      apply continue_eq
      intro hit
      cases hit with
      | true => rfl
      | false =>
        rw [ite_eq_right (by decide : ¬ false = true),ite_eq_right (by decide : ¬ false = true)]
        rw [Flow.Linear.Query.bind,test,Flow.Linear.Query.lookup]
        cases w.read "BigUint64Array" with
        | none => rfl
        | some x =>
          cases x with
          | primitive | symbol => rfl
          | object k =>
            dsimp only [Bind.bind,Option.bind]
            rw [Flow.Linear.Query.read]
            exact continue_eq fun _ => rfl

theorem response_iff {w : World} : Trace (responsePlan w) () v () ↔ response w = some v := by
  rw [Trace,Flow.Linear.Query.trace,response_eq]

def collectPlan (w : World) (x : V) : Code Unit Values.Datum :=
  if w.typeof x = "bigint" then fetch (ForOf.Resize.observed x) fun n => .done (.number n)
  else match x with
    | .primitive u => .done u
    | _ => .blocked "primitive expected"

theorem collect_eq (w : World) (x : V) : eval (collectPlan w x) = collect w x := by
  unfold collectPlan collect
  by_cases big : w.typeof x = "bigint"
  · rw [ite_eq_left big,ite_eq_left big]
    cases ForOf.Resize.observed x <;> rfl
  · rw [ite_eq_right big,ite_eq_right big]
    cases x <;> rfl

end JsProof.Test262.ResizeMapSpecies
