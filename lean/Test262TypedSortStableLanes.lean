import Test262TypedSortStableWindow
import Test262TypedColumnConvert

/-!
Lossless primitive Number storage on [0,127]. Each element format is
certified against its concrete byte encoder and decoder.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSortStable
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element)
set_option maxHeartbeats 1400000
set_option exponentiation.threshold 4096

def cell (i : Nat) : Datum := .number (.ofNat i)
def preserved (e : Element) (i : Nat) :=
  decide (TypedColumn.lane e (cell i) = some (cell i))

theorem exact {e : Element} (h : Covers (preserved e) 0 128) {n : Nat} (lt : n < 128) :
    TypedColumn.Converts e (cell n) (cell n) :=
  TypedColumn.lane_iff.mp (of_decide_eq_true (by_window h _ lt))
end JsProof.Test262.TypedSortStable
