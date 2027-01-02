import FlowTypedAnswerBody
import FlowTypedArrayBrandDispatch
import FlowTypedArrayMember
import FlowTypedViewValidation
import FlowTypedSetStoreHistory

/-! A projected read preserves the actual receiver. The brand checker
is a partial model of early errors. Requiring that it produces no
early verdict lets the typed traversal handle the call itself. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedAnswerComposition
open TypedAnswer
open TypedArrayStates (Layout target targetId callbackId)
open TypedArrayFamily (Family Factory Features)
open TypedArrayIndex (Snapshot)
open Objects.ArrayCallback (Trail)
open Objects.TypedArrays (Element)
open Objects.DataViews (Bytes)
open ByteConversions (Column)
open Flow.Callback
open Flow.Linear (Code effect require require_iff)
open Flow (Runs)
variable {t : Trial} {xs : Column} {out : Trail Nat} {a : Snapshot}
  {e : Element} {le : Bool} {f : Factory} {mem : Bytes} {l : Layout} {n : Nat}
  {b : TypedAnswer.Batch} {k : Family}
open TypedArrayFamily (projection address)
open TypedCallback (entry name)
open TypedSetStoreComposition (assertResult assert_iff)
open DataViewFlow (Trace)
open TypedArrayFactoryComposition (followed required)
open TypedArrayBrandComposition (applied applied_eq)

def Lookup (t : Trial) (l : Layout) :=
  let h := projection l.kind .prototype (.named (name t.method))
  let key := TypedArrayProperties.propertyKey (.named (name t.method))
  ∀ fallback : Objects.Calls Unit,
    Trace (Flow.OrdinaryAccess.get (TypedIntrinsic.dispatch fallback) (address .prototype l.kind)
      key target 2) h (.normal (.object (entry t.method).id)) h

theorem lookup_iff : Lookup t l ↔ TypedCallback.Inherited l t.method := by
  rw [Lookup,TypedCallback.Inherited]
  refine forall_congr' fun call => ?_
  rw [Trace,Flow.VM.execution_iff,
    Flow.OrdinaryAccess.get_iff (TypedIntrinsic.dispatches call),Objects.get_iff]

def Proceeds (t : Trial) (l : Layout) (n : Nat) :=
  ¬ ∃ out post, Trace (applied (.object (entry t.method).id) target t.arguments)
    (l.store (.live n)) out post

theorem proceeds_iff : Proceeds t l n ↔
    TypedArrayBrands.call (l.store (.live n)) (.object (entry t.method).id) target t.arguments = none := by
  constructor
  · intro skipped
    cases eq : TypedArrayBrands.call (l.store (.live n)) (.object (entry t.method).id) target t.arguments with
    | none => rfl
    | some out =>
      apply False.elim; apply skipped; refine ⟨out,l.store (.live n),?_⟩
      rw [Trace,Flow.Linear.trace_iff,applied_eq,eq]
      rfl
  · rintro none ⟨result,post,exec⟩
    rw [Trace,Flow.Linear.trace_iff,applied_eq,none] at exec
    cases exec

def validate (l : Layout) (n : Nat) : Code Unit Unit :=
  let image := l.store (.live n)
  (assertResult (Flow.TypedValidation.enter image.slots image.load target)
    (.normal (l.record (.live n)))).bind fun _ =>
      require (image.callable (.object callbackId) = true) (.done ())

def Opened (t : Trial) (l : Layout) (n : Nat) :=
  Lookup t l ∧ Proceeds t l n ∧ Trace (validate l n) () () ()

theorem opened_iff : Opened t l n ↔ Opens t l n := by
  rw [Opened,lookup_iff,proceeds_iff,validate]
  dsimp only
  rw [followed,required,assert_iff]
  exact ⟨fun ⟨inherited,ok,checked,callable,_⟩ =>
    ⟨inherited,ok,callable,Flow.TypedValidation.enter_iff.mp checked⟩,
    fun old => ⟨old.inherited,old.accepts,Flow.TypedValidation.enter_iff.mpr old.checked,old.callable,.refl⟩⟩

end JsProof.Test262.TypedAnswerComposition
