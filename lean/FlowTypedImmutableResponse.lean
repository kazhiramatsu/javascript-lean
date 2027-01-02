import FlowClassDescriptorDefine
import FlowClassLinearFallback
import FlowTypedArrayMember
import FlowTypedImmutableDefine
import FlowTypedImmutableJSON
import Test262TypedImmutableDefineProbe

/-! Conversion uses the actual descriptor object and the ordered
HasProperty/Get validation steps. Its result is distinct from the
Boolean returned by DefineOwnProperty and the throwing variant. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ImmutableDefineFlow
open Objects.TypedArrays.Immutable (Protection)
open Objects (Descriptor Heap Key)
open Values (Number Datum)
open TypedArrayIndex (Snapshot locate route)
open Flow.Linear (Code fetch effect)
open Flow.Linear.Query (eval)
open DataViewFlow (Trace)
variable {S : Type} {a : Snapshot} {k : Key} {h : Heap S} {lock : Protection}
  {n : Number} {i : Nat}
open Objects.Properties (Fields)
open TypedArrayWrite (Layout State Primitive fromHeap fromView)
variable {fields : Fields} {c : Layout} {hook : Primitive S} {s t : State S}
  {reply : Objects.Completion Bool}
open Objects.Assign (indexKey)
open Objects.Properties (Hooks)
open TypedImmutableDefine (Event observed readBack Defined Probe Mask Change edited bag order zero)
open TypedImmutableIndex (frozen)
open Values (Text)
open Flow.Linear (machine)
variable {m : Mask} {d : Change} {b reflect bad answer : Bool} {alt : Text}
  {hooks : Hooks S} {event : Event}

def Gather (o : Objects.Object) (fields : Fields) :=
  ∀ (S : Type) (hooks : Hooks S) (h : Heap S) (i : Nat), h.node i = some o →
    Trace (Flow.DescriptorEffect.descriptor hooks (TypedIntrinsic.dispatch hooks.call) 1 (.object i))
      h (.normal fields) h

theorem gather_iff {o : Objects.Object} : Gather o fields ↔
    ∀ (S : Type) (hooks : Hooks S) (h : Heap S) (i : Nat), h.node i = some o →
      Objects.Properties.toDescriptor hooks h 1 (.object i) = some (.normal fields,h) := by
  have matchAt (S : Type) (hooks : Hooks S) (h : Heap S) (i : Nat) :
      Trace (Flow.DescriptorEffect.descriptor hooks (TypedIntrinsic.dispatch hooks.call) 1 (.object i))
          h (.normal fields) h ↔
        Objects.Properties.toDescriptor hooks h 1 (.object i) = some (.normal fields,h) := by
    rw [Trace,Flow.Linear.trace_iff,Flow.Linear.effect_of_implements
      (Flow.DescriptorEffect.descriptor_iff (hooks := hooks) (TypedIntrinsic.dispatches hooks.call) _ _)]
  exact ⟨fun ok S g h i eq => (matchAt S g h i).mp (ok S g h i eq),
    fun ok S g h i eq => (matchAt S g h i).mpr (ok S g h i eq)⟩

def Apply (lock : Protection) (a : Snapshot) (fields : Fields) (answer : Bool) :=
  ∀ (S : Type) (h : Heap S) (hook : Primitive S),
    Trace (define lock hook (fromView a) (indexKey 0) fields)
      (fromHeap a h) (.normal answer) (fromHeap a h)

theorem apply_iff : Apply lock a fields answer ↔ Defined lock a fields answer :=
  ⟨fun ok S h g => define_iff.mp (ok S h g),fun ok S h g => define_iff.mpr (ok S h g)⟩

def Current (lock : Protection) (a : Snapshot) (b : Bool) :=
  ∀ (S : Type) (h : Heap S), Trace (ImmutableProbe.own lock a h (indexKey 0)) ()
    (some (frozen (zero b))) ()

theorem current_iff : Current lock a b ↔ readBack lock a b :=
  ⟨fun ok S h => ImmutableProbe.own_iff.mp (ok S h),
    fun ok S h => ImmutableProbe.own_iff.mpr (ok S h)⟩

end JsProof.Test262.ImmutableDefineFlow
