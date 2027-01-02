import FlowResizeRangesCast
import FlowTypedRABHelper
import Test262TypedRABFill

/-! Resolve the typed family before constructing the value argument.
A BigInt argument triggers conversion outside the built-in. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ResizeFill
open IteratorResize (Buffer Region span extent)
open Objects.TypedArrays (Witness Element)
open Objects.TypedArrays.Window (Span)
open Objects.DataViews (Bytes zeros)
open Objects.Resizable (Block)
open Flow.Linear (Code machine effect require require_iff isolate)
open Flow (Runs)
open DataViewFlow (Trace)
open TypedRABFill (Scenario fixed initial bigBranch)
open TypedResizeComposition (snapshot snapshot_iff)
open IteratorStable (empty)
open IteratorSearch (start)
open IteratorResizeCallback (Memory shape)
open TypedArrayResize (format)
open GeneratorMeta (num)
variable {e : Element} {le big d : Bool} {r : Scenario} {b : Block}
open ResizeAccess (test)
open Flow.Linear.Query (eval)
open GeneratorMeta (World)

def branch (w : World) : Code Unit Bool :=
  (test w "BigInt64Array").bind fun yes =>
    if yes then .done true else test w "BigUint64Array"

theorem branch_iff : Trace (branch (shape e d)) () big () ↔ bigBranch e d = some big := by
  rw [Trace,Flow.Linear.Query.trace]
  suffices eval (branch (shape e d)) = bigBranch e d by rw [this]
  unfold branch bigBranch
  dsimp only
  rw [Flow.Linear.Query.bind,test,Flow.Linear.Query.lookup,
    show (shape e d).read "BigInt64Array" = some (.object 4) from rfl]
  dsimp only [Bind.bind,Option.bind]
  rw [Flow.Linear.Query.read]
  apply Flow.Linear.continue_eq
  intro yes
  cases yes with
  | true => rfl
  | false =>
    rw [ite_eq_right (by decide : ¬ false = true),ite_eq_right (by decide : ¬ false = true)]
    rw [test,Flow.Linear.Query.lookup,
      show (shape e d).read "BigUint64Array" = some (.object 5) from rfl]
    exact Flow.Linear.Query.read _

def Converted (r : Scenario) (big : Bool) :=
  if big then
    Trace (ResizeAt.primitive r.change (r.arg .value r.value)) start
      (.normal (num r.value)) (r.before true) ∧
    Trace (Flow.Linear.fetch (BigIntConversion.invoke (num r.value)) .done) ()
      (.value r.value) ()
  else r.before false = start

theorem converted_iff : Converted r big ↔ r.Converted big := by
  cases big with
  | false => rfl
  | true =>
    unfold Converted Scenario.Converted
    rw [ite_eq_left rfl,ite_eq_left rfl,ResizeAt.primitive_iff]
    apply and_congr Iff.rfl
    rw [Trace,Flow.Linear.Query.trace,Flow.Linear.Query.read,BigIntConversion.called_iff]

end JsProof.Test262.ResizeFill
