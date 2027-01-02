import FlowDataViewBytesScript
import FlowLinearIsolate
import FlowLinearChange
import FlowLinearOptional
import Test262DataViewConversion

/-!
The checked table is traversed at one freshly constructed view. Keep the
allocation effects, the slot and the optional Uint8Array alias. Both DataView
addresses are calculated by the ordinary Get/SetViewValue plan.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.DataViewConversionComposition
open Objects Objects.DataViews DataViewConversion Flow.Linear
open ByteConversions (Table Column atIndex)
open Values (Datum)
open DataViewFlow (Trace)
variable {p : DataViewConversion.Program} {s : Site} {t : Table} {xs : Column} {x y : Datum}
    {i : Nat} {mem next final : Bytes} {v : Objects.Value}


structure Prepared (p : DataViewConversion.Program) (s : Site) : Prop where
  allocated : Trace (DataViewBytesComposition.program (setup p)) {} [] s.world
  buffer : s.world.scope.target p.buffer = some s.buffer
  view : s.world.scope.target p.view = some s.view
  slot : DataViewTable.slots s.world.scope.heap s.view = some s.slot
  result : p.returnedUndefined = true
  admitted : p.mode.allowed = true
  identity : s.slot.buffer = s.buffer
  origin : s.slot.offset = 0
  capacity : s.slot.size s.view (s.world.scope.observe s.buffer) = some p.size
  sized : p.mode.format.width ≤ p.size
  shared : ∀ name, p.alias = some name →
    p.mode.format = .uint8 ∧ s.world.scope.byte name 0 = some (s.access p none)

theorem prepared_iff : Prepared p s ↔ Ready p s := by
  constructor
  · intro a
    exact ⟨⟨DataViewBytesComposition.script_iff.mp a.allocated,a.buffer,a.view,a.slot⟩,
      a.result,a.admitted,a.identity,a.origin,a.capacity,a.sized,a.shared⟩
  · intro a
    exact ⟨DataViewBytesComposition.script_iff.mpr a.allocated,a.buffer,a.view,a.slot,
      a.result,a.admitted,a.identity,a.origin,a.capacity,a.sized,a.shared⟩

def locatePlan (p : DataViewConversion.Program) (s : Site) (arg : Option Objects.Value) :=
  DataViewFlow.ordered (DataViewTable.slots s.world.scope.heap) (.object s.view)
    ⟨arg.isSome,p.mode.format⟩ (actions (arg.getD .undef))
    (.done (.ok 0)) (.done (.ok (arg.getD .undef)))

theorem located (ok : Prepared p s) (arg : Option Objects.Value) :
    Trace (locatePlan p s arg) s.world.scope (.ok (s.access p arg)) s.world.scope :=
  (DataViewFlow.ordered_iff (input := actions (arg.getD .undef))
    (fun _ => rfl) (fun _ => rfl)).mpr ((prepared_iff.mp ok).prepares arg)

def address (p : DataViewConversion.Program) (s : Site) (arg : Option Objects.Value) : Code Bytes Access :=
  (isolate s.world.scope (locatePlan p s arg)).bind fun pair =>
    match pair.1 with
    | .ok a => .done a
    | .error _ => .blocked "unexpected DataView failure"

theorem address_eq (ok : Prepared p s) (arg : Option Objects.Value) :
    effect (address p s arg) mem = some (s.access p arg,mem) := by
  rw [address,sequence,isolate_eq,trace_iff.mp (located ok arg)]
  rfl

def readAddress (p : DataViewConversion.Program) (s : Site) : Code Bytes Access :=
  match p.alias with
  | none => address p s none
  | some name => fetch (s.world.scope.byte name 0) .done

theorem read_eq (ok : Prepared p s) :
    effect (readAddress p s) mem = some (s.access p none,mem) := by
  rw [readAddress]
  cases h : p.alias with
  | none => exact address_eq ok none
  | some name => dsimp only; rw [(ok.shared name h).2]; rfl

end JsProof.Test262.DataViewConversionComposition
