import FlowClassBoxObserve
import FlowClassInspect

/-! Display only handles the supported ordinary receiver and wrapper
    cases. An own override or a disallowed locale route cannot silently
    select the default object tag. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Test262.ObjectBox.BoxFlow
open Objects
open GeneratorMeta (V key str num flag)
open Flow.Linear (effect machine sequence fetch insist emit)
open Flow.Linear.Commands (receipt)
open Flow.Linear.Query (Reads)

def render (v : V) : Code V :=
  fetch (text v) fun s => .done (.primitive (.text s))

theorem rendered (v h) :
    Reads h (render v) (do return .primitive (.text (← text v))) := by
  apply Reads.fetch
  exact fun _ => rfl

def defaultTag (i : ObjectId) (localize : Bool) : Code V :=
  .read fun h =>
  match internal h i with
  | some inner => insist (!localize) (render inner)
  | none =>
    insist (!callable h i && !h.extra.arrays.contains i && i != Brand.array.prototype &&
      i != Brand.symbol.prototype && i != Brand.bigint.prototype)
      (.done (str "[object Object]"))

def showValue (localize : Bool) (v : V) : Code V :=
  match v with
  | .object i =>
    .read fun h =>
    fetch (h.node i) fun o =>
    insist (o.own (key "toString")).isNone <|
    if localize then insist (o.own (key "toLocaleString")).isNone (defaultTag i localize)
    else defaultTag i localize
  | _ => insist (!localize && (wrapperType v).isSome) (render v)

theorem shows (localize v h) : Reads h (showValue localize v) (display h localize v) := by
  cases v with
  | object i =>
    rw [showValue,display]
    change Reads h (fetch (h.node i) _) _
    apply Reads.fetch
    intro o
    apply Reads.insist
    cases localize <;> first
      | rw [ite_eq_right (by decide),ite_eq_right (by decide)]
      | rw [ite_eq_left rfl,ite_eq_left rfl]; apply Reads.insist
    all_goals
      unfold defaultTag Reads
      rw [effect]
      cases internal h i with
      | some inner => exact Reads.insist (rendered inner h)
      | none => exact Reads.insist (show Reads h (.done _) (some _) from rfl)
  | primitive p =>
    dsimp only [showValue,display]
    exact Reads.insist (rendered _ h)
  | symbol i =>
    dsimp only [showValue,display]
    exact Reads.insist (rendered _ h)

end JsProof.Test262.ObjectBox.BoxFlow
