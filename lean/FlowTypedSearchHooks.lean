import FlowTypedSearchInvoke
import FlowTypedCtorBufferHook
import Test262TypedSearch

/-!
Execute valueOf in the ordinary conversion machine. Hook-local
objects have fresh storage per assertion. Only the observable result
and the detachment bit cross back into the search.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TypedSearchComposition
open Objects Flow.Linear
open Objects.TypedArrays.Search (Input Backing SnapshotOf Invoked Faithful Matched observe)
open ArraySearch (Method Window Offset Query Trail)
open DataViewFlow (Trace)
variable {S A : Type} {q : Query A} {r : TypedArrays.Search.Read} {h t : Heap A}
  {log : Trail A} {p : Input S} {d : Backing S A} {s u : S} {i : Option Nat}
open TypedSearch
open TypedArrayIndex (Snapshot)
open ByteConversions (Column)
variable {cb : Call} {a : Snapshot} {col : Column} {cs ds : List Call}
  {host : Bool} {origin : From} {response : Response}


def returning (p : DataViewPrimitive.Hooks) :
    Code DataViewPrimitive.ResultHeap (Objects.Completion Objects.Value) :=
  Flow.Coercion.run (Flow.Coercion.methods (DataViewPrimitive.ops p))
    DataViewPrimitive.symbol (some .number) (.object 0)

theorem returning_eq (n : Nat) :
    let arg := TypedCtorIndex.Hooks.mk n 0
    let methods := arg.projection false
    effect (returning methods) (DataViewPrimitive.initial methods) = some (arg.output false) := by
  intro arg methods
  exact runs_iff.mp ((Flow.Coercion.converts (Flow.Coercion.models machine
    (DataViewPrimitive.ops methods))).mpr (arg.called false))

def offsetOf : Answer → Objects.Completion (Option Offset)
  | .normal (.primitive (.number n)) => .normal (some (ArraySearch.truncate n))
  | .throwValue v => .throwValue v
  | _ => .typeError

def valueOf (n : Nat) : OffsetPlan Bool :=
  let p := (TypedCtorIndex.Hooks.mk n 0).projection false
  (isolate (DataViewPrimitive.initial p) (returning p)).bind fun reply =>
    .done (offsetOf reply.1)

theorem valueOf_eq (n : Nat) : effect (valueOf n) false = some (reply (.ofNat n)) := by
  have ok := returning_eq n
  dsimp only at ok
  rw [valueOf]
  dsimp only
  rw [Flow.Linear.sequence,isolate_eq,ok]
  rfl

def hook (cap : TypedArrays.Capacity) (arg : Option Nat) : OffsetPlan Bool :=
  (isolate (TypedCtorBuffer.Coercion.realm ⟨cap,0⟩) (TypedCtorBufferComposition.hook arg)).bind
    fun receipt =>
      .write (receipt.2.extra.detached != 0) (.done (offsetOf receipt.1))

theorem poison_eq (cap : TypedArrays.Capacity) :
    effect (hook cap none) false =
      some (.throwValue TypedCtorBuffer.Coercion.exception,false) := by
  have ok := trace_iff.mp (TypedCtorBufferComposition.hook_iff.mpr
    (TypedCtorBuffer.Coercion.thrown ⟨cap,0⟩).1)
  rw [hook,Flow.Linear.sequence,isolate_eq,ok]
  rfl

theorem detach_eq (cap : TypedArrays.Capacity) :
    effect (hook cap (some 0)) false = some (reply .posZero true) := by
  have ok := trace_iff.mp (TypedCtorBufferComposition.hook_iff.mpr
    (TypedCtorBuffer.Coercion.called ⟨cap,0⟩ 0))
  rw [hook,Flow.Linear.sequence,isolate_eq,ok]
  rfl

end JsProof.Test262.TypedSearchComposition
