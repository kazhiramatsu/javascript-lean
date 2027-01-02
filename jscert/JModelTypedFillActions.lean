import JModelTypedFillConversions
import FlowTypedSetStorePrefix
import FlowTypedRangeLookup

/-!
For each call resolve fill, run the input hooks and range validation,
and check the actual edits when a scalar is returned. A reset builds
a fresh typed sample. Failed calls may reuse the sample.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.TypedFillActions
open Test262 Objects Test262.TypedFillCoerce
open TypedArrayFamily (Family Factory)
open TypedSetOffset (Arg)
open Objects.TypedArrays (Element Witness)
open Values (Datum)
open Flow.Linear (Code effect)
open AsyncMachine (Ends)
open TypedFillConversions (openView prepares)
open TypedStaticStore (record layout)
open TypedSetStoreComposition (Built built_iff)
open TypedRangeComposition (Linked linked_iff)

def ResultObserved (w : Witness) (init : Datum) : Claim → TypedFillCoerce.Result → Prop
  | .wrongType,.wrongType | .invalidSyntax,.invalidSyntax => True
  | .same d,.normal x => TypedRangeFillComposition.Proven w [init] [d] x 0 1
  | _,_ => False

theorem observation_iff {w : Witness} {init : Datum} {c : Claim} {r : TypedFillCoerce.Result} :
    ResultObserved w init c r ↔ Observation w init c r := by
  cases c <;> cases r <;> first | exact Iff.rfl | exact TypedRangeFillComposition.answer_iff

def Trial (k : Family) (e : Element) (f : Factory) (init : Datum) (c : TypedFillCoerce.Call) :=
  let w := record 1 e f
  let x := c.value
  Linked "fill" TypedRange.filler (layout 1 e f) w.capacity ∧
  ∃ r, Ends (TypedFillCoerceComposition.convert k x.primitive) () r () ∧
    Ends (openView k x w.length) (x.heap {}) (outcome (x.heap {} x.calls) r).1
      (outcome (x.heap {} x.calls) r).2 ∧ ResultObserved w init c.claim r

theorem trial_iff {k : Family} {e : Element} {f : Factory} {x : Datum}
    {c : TypedFillCoerce.Call} :
    Trial k e f x c ↔ Executes k e f x c := by
  refine and_congr linked_iff (exists_congr fun r =>
    and_congr ?_ (and_congr prepares observation_iff))
  exact ⟨fun ran => (TypedFillCoerceComposition.convert_iff.mp ran).1,
    fun seen => TypedFillCoerceComposition.convert_iff.mpr ⟨seen,rfl⟩⟩

inductive Script (k : Family) (e : Element) (f : Factory) : Cursor → List TypedFillCoerce.Step → Prop where
  | done {state : Cursor} : state.complete = true → Script k e f state []
  | reset {state : Cursor} : state.complete = true → Built [x] [] e f →
      Script k e f (.sample x false) tail → Script k e f state (.reset x :: tail)
  | invoke : Trial k e f x call →
      Script k e f (call.claim.next x) tail → Script k e f (.sample x used) (.invoke call :: tail)

theorem script_iff {k : Family} {e : Element} {f : Factory} :
    Script k e f state steps ↔ Steps k e f state steps := by
  constructor
  · intro ran
    induction ran with
    | done ok => exact .done ok
    | reset saved built _ ih => exact .reset saved (built_iff.mp built) ih
    | invoke tested _ ih => exact .invoke (trial_iff.mp tested) ih
  · intro ran
    induction ran with
    | done ok => exact .done ok
    | reset saved built _ ih => exact .reset saved (built_iff.mpr built) ih
    | invoke tested _ ih => exact .invoke (trial_iff.mpr tested) ih

end JsProof.JSCert.Registered.TypedFillActions
