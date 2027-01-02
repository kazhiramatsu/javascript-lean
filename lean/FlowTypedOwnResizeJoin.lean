import Test262TypedOwnResize
import FlowLocaleArray
import FlowTypedArrayMember
import FlowTypedResizeView

/-! Join the projected key or membership list on its own array. The
array's length and each indexed property are fetched through ordinary
property access. Only flag and string values have a text conversion. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedOwnResizeComposition
open TypedOwnResize
open Objects.TypedArrays (Witness Element)
open Objects.Resizable (Block)
open TypedArrayFamily (Family Features)
open Values (Text)
open DataViewFlow (Trace)
open Flow.Linear (Code machine)
variable {w : Witness} {e : Element} {b : Block} {s : Text}
  {p : TypedOwnResize.Program} {has fixed : Bool} {cs : List Change}
open TypedOwnResize.Projection (ops world comma Joined)
open Flow.Effect (Implements)
open Flow.LocaleSchedule (join join_trace)

def methods : Flow.JoinSchedule.Methods Unit Empty Empty where
  base := {
    box := fun _ => .blocked "no primitive receiver"
    get := fun i k => TypedIntrinsic.read (fun _ _ _ t => (.typeError,t)) i k 1
    has := fun _ _ => .blocked "unexpected has"
    convert := fun v => .action (fun h => ops.base.convert h v) "expected numeric length" }
  text := fun v => .action (fun h => ops.text h v) "expected string or flag"

theorem methods_ok : Flow.JoinSchedule.Models machine methods ops := by
  constructor
  · constructor
    · intro _; exact Implements.blocked _
    · intro i k h out t
      exact TypedIntrinsic.read_iff.trans Objects.get_iff
    · intro _ _; exact Implements.blocked _
    · intro v h out t
      change Flow.Runs _ (Flow.Plan.action _ _) _ _ _ ↔ _
      rw [Flow.Linear.runs_iff,Flow.Linear.action]
  · intro v h out t
    change Flow.Runs _ (Flow.Plan.action _ _) _ _ _ ↔ _
    rw [Flow.Linear.runs_iff,Flow.Linear.action]

def Rendered (xs : List Objects.Value) (s : Text) :=
  Trace (join methods (.object 0) comma) (world xs) (.normal s,xs.length) (world xs)

theorem rendered_iff {xs : List Objects.Value} : Rendered xs s ↔ Joined xs s :=
  join_trace methods_ok

end JsProof.Test262.TypedOwnResizeComposition
