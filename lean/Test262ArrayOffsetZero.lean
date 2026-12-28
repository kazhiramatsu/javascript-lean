import Test262ArrayOffsetCall

/-!
An empty array-valued length calls Array.prototype.toString and
join. The captured numeric length is zero. No indexed property or
offset conversion can be observed in this execution.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayOffset
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text datum Reader)
open IteratorCopy.Read (endAssertion)
open IteratorBuild.Read (same)
open IteratorCells (State Memory plain literal)
open IteratorCells.Read (binding value elements)
open IteratorCells.Id (root source control expected arrayProto arrayCtor repeated global)
open Assign (lengthKey indexKey)
open ArrayThis (checkedField checked_get methodId variableSlot)
open ArrayThis.Read (bool returned)
open ArrayPrepare (functionProto callId)
open ArrayPrepare.Read (small functionBody assertTrue)
open IteratorMutate (setValue assigned)
open ArraySearch (Method Request)
open ArraySearch.Gap (Replayed Accounted)
open ArrayHost (methodName)
open ArrayZero (Width arrayText joinId intrinsic ownNumber ownText inheritedNumber)

def empty := Size.ordinary .array
def inline := empty.realm (table empty []) (Aux.globals empty)

theorem empty_created : setup empty (.saved none) = some (source,inline) := rfl

set_option exponentiation.threshold 4096 in
theorem empty_join :
    ArrayJoin.Stringifies ArrayZero.dispatch inline (.object expected)
      (.normal (.primitive (.text [])),inline) ∧
    ArrayJoin.Executes ArrayZero.arrayOps inline (.object expected) .undef (.normal [],inline) 0 := by
  exact ⟨ArrayJoin.stringify_iff.mp rfl,ArrayJoin.invoke_iff.mp
    (show ArrayJoin.invoke ArrayZero.arrayOps inline (.object expected) .undef 0 =
      some (.normal [],inline) from rfl) |>.elim fun _ e =>
      (Nat.eq_zero_of_le_zero e.2) ▸ e.1⟩

set_option exponentiation.threshold 4096 in
theorem empty_search {r : Request} (receiver : r.receiver = .object source) (fuel : Nat) :
    ArraySearch.run empty.ops inline r fuel = some ⟨.normal none,inline,[]⟩ := by
  have box : ArraySearch.toObject empty.ops inline r.receiver = some (.normal source,inline) := by
    rw [receiver];rfl
  have read : empty.ops.get inline source lengthKey = some (.normal (.object expected),inline) := rfl
  have conv : empty.ops.convert inline (.object expected) =
      some (.normal (ArraySearch.truncate .posZero),inline) := by
    have first : Conversion.Exotic.Converts empty.numbers.conversion empty.numbers.toPrimitive
        inline (some .number) (.object expected) (.normal (.primitive (.text [])),inline) :=
      Conversion.Exotic.run_iff.mp rfl
    have second : empty.numbers.codec.asNumber (.primitive (.text [])) = some (.normal .posZero) := by
      change (NumericText.toNumber []).map _ = _
      rw [ArrayZero.empty_number];rfl
    have parsed : Objects.Strings.toNumber empty.numbers inline (.object expected) =
        some (.normal .posZero,inline) := Objects.Strings.coerce_iff.mpr (.value first second)
    change Size.convert empty inline (.object expected) = _
    rw [Size.convert,parsed];rfl
  exact ArraySearch.empty box read conv rfl
end JsProof.Test262.ArrayOffset
