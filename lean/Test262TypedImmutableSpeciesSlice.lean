import Test262TypedImmutableSpeciesRealm
import Test262TypedRangeRealm
import ObjectTypedWindowPrepare

/-!
The start and end objects expose independent valueOf methods.
ToPrimitive and ToNumber must complete in that order for the two
operands before the constructor getter is read.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedImmutableSpecies
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrays.Immutable (Access)
open TypedArrayFamily (Family Features Factory Visits)
open ByteConversions (Column atIndex)
open KeyedTable.Read (take datum text word Reader)
open TypedCallback.Read (binding raises finish)
open Assignments (ascii)

open TypedArrays.Immutable (World Transferred)
open TypedArrayResize (format)
open TypedArrayIndex (Snapshot Filled)
open TypedImmutableGate (Converted Prepared column length full)
open DataViews (Bytes zeros)

open TypedArrays.Immutable.Create (Produced)
open TypedArrays.Species (Arguments)
open SpeciesConstructor (ctorKey)

def coercion : Conversion.Operations State where
  get h i key := get getter h i key (.object i) h.nodes.length
  callable _ v := decide (v = .object 9 ∨ v = .object 10)
  call h v self args := do
    let .object i := v | none
    return getter i self args h

def rangeOps := TypedRange.operations (fun _ => none) coercion false

def query : TypedArrays.Window.Request := ⟨.slice,.object 7,.object 8⟩
def cut : TypedArrays.Window.Span := ⟨0,2,false⟩

def sliced : State := log (log {} .first) .last

theorem arguments :
    Conversion.Exotic.Converts coercion Symbols.Constant.toPrimitive.id (point {}) (some .number)
      (.object 7) (.normal (num 0),point (log {} .first)) ∧
    Conversion.Exotic.Converts coercion Symbols.Constant.toPrimitive.id (point (log {} .first))
      (some .number) (.object 8) (.normal (num 2),point sliced) :=
  ⟨Conversion.Exotic.run_iff.mp rfl,Conversion.Exotic.run_iff.mp rfl⟩

set_option exponentiation.threshold 4096 in
theorem converted {w : Witness} (size : w.length = some 2) :
    TypedArrays.Window.Prepared rangeOps w query (point {}) (.normal cut,point sliced) := by
  rw [← TypedArrays.Window.prepared_iff,TypedArrays.Window.prepare,
    TypedArrays.Window.ordinary_length _ size]
  exact show TypedArrays.Window.convert rangeOps w.view query 2 (point {}) =
      some (.normal cut,point sliced) from rfl
end JsProof.Test262.TypedImmutableSpecies
