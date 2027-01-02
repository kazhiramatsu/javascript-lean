import FlowResizeRestoredSequence
import FlowTypedRABHelper
import FlowClassToPrimitiveExotic

/-! Helper conversions inspect both BigInt constructors. Conversion
of a diagnostic template runs the supplied string method by way of
the exotic and ordinary primitive conversion plans. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ResizeRestored
open TypedRABRestored (snap layout state fresh opening value)
open Objects (Heap)
open Objects.Resizable (Block)
open Objects.TypedArrays (Element)
open Objects.Assign (indexKey)
open ForOf.Resize (scalar)
open TypedArrayIndex (Snapshot)
open Flow.Linear (Code machine effect require require_iff)
open Flow (Runs)
open DataViewFlow (Trace)
variable {S : Type} {e : Element} {le live : Bool} {a : Snapshot} {x : Objects.Value}
  {n m k i v : Nat} {b s t u : Block} {f : Nat → Nat} {p : TypedRABRestored.Program}
open Objects.Conversion (Operations toStringKey)
open Values (Number)
open Flow.Coercion (run methods models)
open ResizeAccess (convert convert_iff)

def Interpolates :=
  ∀ {S : Type} (ops : Operations S) (h : Heap S) i sym method str,
    ops.get h i (.symbol sym) = some (.normal .undef,h) →
    ops.get h i toStringKey = some (.normal method,h) →
    ops.callable h method = true →
    ops.call h method (.object i) [] = some (.normal (.primitive (.text str)),h) →
    Trace (run (methods ops) sym (some .string) (.object i)) h
      (.normal (.primitive (.text str))) h

theorem interpolates_iff : Interpolates ↔ TypedRABRestored.Interpolates := by
  constructor
  · intro ok S ops h i sym method str a b c d
    exact (Flow.Coercion.run_iff (models machine ops) sym (some .string) (.object i)).mp
      (Flow.VM.execution_iff.mp (ok ops h i sym method str a b c d))
  · intro ok S ops h i sym method str a b c d
    exact Flow.VM.execution_iff.mpr
      ((Flow.Coercion.run_iff (models machine ops) sym (some .string) (.object i)).mpr
        (ok ops h i sym method str a b c d))

structure Helpers (e : Element) : Prop where
  argument : ∀ (derived : Bool) j, j ≤ 10 →
    Trace (convert e derived j) () (.primitive (scalar e j)) ()
  exact : ∀ j, j ≤ 10 → (Number.ofNat j).finiteUnits = some (false,j*2^1074)
  number : ∀ j, ForOf.Resize.observed (.primitive (scalar e j)) = some (.ofNat j)
  template : Interpolates

theorem helpers_iff : Helpers e ↔ TypedRABRestored.Helpers e :=
  ⟨fun h => ⟨fun d j lt => convert_iff.mp (h.argument d j lt),h.exact,h.number,
      interpolates_iff.mp h.template⟩,
   fun h => ⟨fun d j lt => convert_iff.mpr (h.argument d j lt),h.exact,h.number,
      interpolates_iff.mpr h.template⟩⟩

end JsProof.Test262.ResizeRestored
