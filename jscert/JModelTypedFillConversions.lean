import JModelAsyncMachine
import Test262TypedFillCoerce
import FlowTypedFillCoerceCast
import FlowTypedSetOffsetPort
import FlowTypedRangeFillWrites

/-!
Connect both instrumented primitive conversions to the range VM.
A failed BigInt parse allocates the fresh syntax error at the current
heap boundary. A wrong primitive type gives TypeError without allocation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.TypedFillConversions
open Test262 Objects Test262.TypedFillCoerce
open TypedArrayFamily (Family Factory)
open TypedSetOffset (Arg)
open Objects.TypedArrays (Element Witness)
open Values (Datum)
open Flow.Linear (Code effect)
open AsyncMachine (Ends)
open TypedFillCoerceComposition (convert convert_effect)
open TypedIntrinsic (dispatch dispatches)
open TypedPrimitiveComposition (after after_effect)
open Flow.TypedRanges (Port Models)

def scalar (k : Family) (x : Datum) : Code TypedFillCoerce.Local (Objects.Completion Datum) :=
  (convert k x).bind fun
    | .normal v => .done (.normal v)
    | .wrongType => .done .typeError
    | .invalidSyntax => Flow.Linear.emit raised

theorem scalar_effect (k : Family) (x : Datum) (h : TypedFillCoerce.Local) :
    effect (scalar k x) h = TypedFillCoerce.scalar k x h := by
  rw [scalar,Flow.Linear.sequence,convert_effect,TypedFillCoerce.scalar]
  cases cast k x with
  | none => rfl
  | some v => cases v <;> rfl

def port (k : Family) (x : Arg) (size : Option Nat) : Port HeapState where
  check := .done size
  number := TypedSetOffsetComposition.conversion x
  scalar v := after (TypedTransferPlans.raw (dispatch x.hooks.call) x.hooks.callable v)
    (scalar k)

theorem models (k : Family) (x : Arg) (size : Option Nat) :
    Models (port k x size) (machine k x size) :=
  ⟨fun _ => rfl,TypedSetOffsetComposition.convert_effect x,
    fun v h => after_effect
      (TypedTransferPlans.raw_effect (dispatches x.hooks.call) x.hooks.callable v h)
      (scalar_effect k)⟩

def openView (k : Family) (x : Arg) (size : Option Nat) :=
  Flow.TypedRanges.prepare (port k x size) (request x)

theorem prepares {k : Family} {x : Arg} {size : Option Nat} {r : TypedFillCoerce.Result} :
    Ends (openView k x size) (x.heap {}) (outcome (x.heap {} x.calls) r).1
      (outcome (x.heap {} x.calls) r).2 ↔
    Objects.TypedArrays.Ranges.Runs (machine k x size) (x.heap {}) (request x)
      (outcome (x.heap {} x.calls) r) :=
  Flow.TypedRanges.prepare_iff (models k x size)

theorem syntax_error {k : Family} {x : Datum} (h : TypedFillCoerce.Local)
    (bad : cast k x = some .invalidSyntax) :
    ∃ t, Ends (scalar k x) h (.throwValue (.object h.nodes.length)) t ∧
      t.node h.nodes.length = some {prototype := some 0} ∧ t.extra = h.extra := by
  refine ⟨(raised (α := Datum) h).2,?_,(syntax_fresh h).2⟩
  rw [AsyncMachine.relation,Flow.Linear.runs_iff,scalar_effect,TypedFillCoerce.scalar,bad]
  rfl

end JsProof.JSCert.Registered.TypedFillConversions
