import FlowTypedAnswerBatch
import FlowTypedViewValidation
import FlowLinearSnapshot
import Test262TypedChange

/-! The initial call is a guard. A definite failure ends execution.
A fall-through has to be witnessed by both the dispatch and the
specified entry. Independently validate the physical view. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedChangeComposition
open TypedChange
open TypedArrayFamily (Family Factory Features)
open TypedArrayIndex (Snapshot)
open TypedArrayStates (Layout target)
open Objects.TypedArrays (Element Witness)
open ByteConversions (Column)
open Values (Datum)
open Flow.Linear (Code effect ask ask_iff)
open DataViewFlow (Trace)
variable {r : TypedChange.Row} {op : TypedChange.Action} {a : Snapshot}
  {n i : Nat} {l : Layout} {w : Witness} {e : Element} {f : Factory} {le : Bool}
  {xs ys : Column} {h t : Objects.DataViews.History}
open TypedArrayFamily (projection address)
open TypedArrayBrandComposition (applied applied_eq method method_eq)
open Flow.Linear (snapshot snapshot_eq)
open GeneratorMeta (V)

def Inherited (name : String) (id : Nat) (l : Layout) :=
  let h := projection l.kind .prototype (.named name)
  let k := TypedArrayProperties.propertyKey (.named name)
  ∀ fn : Objects.Calls Unit, Trace (Flow.OrdinaryAccess.get (TypedIntrinsic.dispatch fn)
    (address .prototype l.kind) k target 2) h (.normal (.object id)) h

theorem inherited_iff {name : String} {id : Nat} :
    Inherited name id l ↔
    let h := projection l.kind .prototype (.named name)
    let k := TypedArrayProperties.propertyKey (.named name)
    ∀ fn : Objects.Calls Unit, Objects.Get fn h (address .prototype l.kind)
      k target 2 (.normal (.object id),h) :=
  forall_congr' fun fn => by
    rw [Trace,Flow.VM.execution_iff,Flow.OrdinaryAccess.get_iff (TypedIntrinsic.dispatches fn),
      Objects.get_iff]

theorem silent_iff {S A : Type} {plan : Code S A} {s : S} {answer : Option A}
    (ok : effect plan s = do return (← answer,s)) :
    Trace (snapshot s plan) () none () ↔ answer = none := by
  rw [Trace,Flow.Linear.trace_iff,snapshot_eq,ok]
  cases answer with
  | none => exact ⟨fun _ => rfl,fun _ => rfl⟩
  | some _ => exact ⟨fun h => (nomatch h),fun h => (nomatch h)⟩

def Continue (store : TypedArrayBrands.Store) (entry : TypedArrayBrands.Entry) (args : List V) :=
  Trace (snapshot store (applied (.object entry.id) target args)) () none () ∧
  Trace (snapshot store (method target args entry.route)) () none ()

theorem continue_iff {store : TypedArrayBrands.Store} {entry : TypedArrayBrands.Entry}
    {args : List V} : Continue store entry args ↔
    TypedArrayBrands.call store (.object entry.id) target args = TypedArrayBrands.enter store target args entry.route ∧
    TypedArrayBrands.enter store target args entry.route = none := by
  rw [Continue,silent_iff (applied_eq _ _ _ _),silent_iff (method_eq _ _ _ _)]
  exact ⟨fun ⟨skip,ok⟩ => ⟨skip.trans ok.symm,ok⟩,fun ⟨same,ok⟩ => ⟨same.trans ok,ok⟩⟩

def Opened (op : TypedChange.Action) (l : Layout) (n : Nat) :=
  let store := l.store (.live n)
  Inherited op.name op.entry.id l ∧ Continue store op.entry op.args ∧
    Trace (Flow.TypedValidation.enter store.slots store.load target) () (.normal (l.record (.live n))) ()

theorem opened_iff : Opened op l n ↔ Opens op l n := by
  unfold Opened Opens
  dsimp only
  exact and_congr inherited_iff
    ((and_congr continue_iff Flow.TypedValidation.enter_iff).trans and_assoc)

end JsProof.Test262.TypedChangeComposition
