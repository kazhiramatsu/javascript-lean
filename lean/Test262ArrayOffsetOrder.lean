import Test262ArrayOffsetConversion

/-!
The ordered conversion theorem covers arbitrary replies, arbitrary
indexed inputs and either Boolean assigned by each user method.
No indexed reads run before both writes and the intermediate allocation.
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

variable (m : Marks) (xs : List (Nat × Item))

theorem first_write :
    Set IteratorCells.invoke (m.start xs) global numericKey (flag m.numeric) (.object global)
      (m.start xs).nodes.length (.normal true,m.first xs) :=
  assigned rfl

theorem second_write :
    Set IteratorCells.invoke (m.next xs) global stringKey (flag m.string) (.object global)
      (m.next xs).nodes.length (.normal true,m.final xs) :=
  assigned rfl

theorem intermediate :
    ∃ i, (m.first xs).node i = none ∧ (m.next xs).node i = some plain ∧
      m.methods.call (m.start xs) (.object ownNumber) (.object expected) [] =
        some (.normal (.object i),m.next xs) :=
  ⟨_,(m.first xs).allocate_fresh plain,(m.first xs).node_allocate plain,rfl⟩

theorem ordered :
    Conversion.Exotic.Converts m.methods Symbols.Constant.toPrimitive.id (m.start xs)
      (some .number) (.object expected) (.normal (.primitive (.text m.reply)),m.final xs) := by
  have absent : m.methods.get (m.start xs) expected (.symbol Symbols.Constant.toPrimitive.id) =
      some (.normal .undef,m.start xs) := rfl
  have first : m.methods.get (m.start xs) expected Conversion.valueOfKey =
      some (.normal (.object ownNumber),m.start xs) := rfl
  obtain ⟨_,_,_,call⟩ := intermediate m xs
  have remaining : m.methods.get (m.next xs) expected Conversion.toStringKey =
      some (.normal (.object ownText),m.next xs) := rfl
  have second : m.methods.call (m.next xs) (.object ownText) (.object expected) [] =
      some (.normal (.primitive (.text m.reply)),m.final xs) := rfl
  exact Conversion.Exotic.FromObject.fallback absent rfl
    (.fallback (.called first rfl call) (.called remaining rfl second))

theorem captured (r : Request) (receiver : r.receiver = .object source)
    {n : Number} (parsed : NumericText.toNumber m.reply = some n) :
    let ops := (Size.marked m).ops
    ArraySearch.prepare ops (m.start xs) r =
      ArraySearch.afterLength ops r source (ArraySearch.toLength (ArraySearch.truncate n))
        (m.final xs) := by
  have primitive : (Size.marked m).numbers.codec.asNumber (.primitive (.text m.reply)) =
      some (.normal n) := by
    change (NumericText.toNumber m.reply).map _ = _
    rw [parsed];rfl
  have converted : Objects.Strings.toNumber (Size.marked m).numbers (m.start xs)
      (.object expected) = some (.normal n,m.final xs) :=
    Objects.Strings.coerce_iff.mpr (.value (ordered m xs) primitive)
  have offset : (Size.marked m).ops.convert (m.start xs) (.object expected) =
      some (.normal (ArraySearch.truncate n),m.final xs) := by
    change (Size.marked m).convert _ _ = _
    rw [Size.convert,converted];rfl
  exact ArraySearch.captured (by rw [receiver];rfl)
    (get_iff.mp (table_length (.marked m) xs)) offset
end JsProof.Test262.ArrayOffset
