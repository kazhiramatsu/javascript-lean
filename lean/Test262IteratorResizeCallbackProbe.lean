import Test262IteratorResizeCallbackView

/-!
Selected is the result of the source-level key probe before any
callback. A missing key is passed as undefined for all find methods.
The other seven methods perform HasProperty first and skip such keys.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorResizeCallback
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Iteration
open TypedArrays (Element Witness)
open DataViews (Bytes zeros)
open Resizable (Block)
open ForOf.Resize (scalar load observed)
open TypedArrayResize (format)
open IteratorResize (Buffer Image Fill written extent Region Site Change owner)
open ArrayCallback (Method Invocation Trail)
open KeyedTable.Read (take text word datum Reader Atom)
open IteratorResize.Read (nat width site)
open Assign (lengthKey indexKey)

def selected (m : Method) (cell : Option V) : Option V :=
  if m.probe = .includes then some (cell.getD .undef) else cell

variable {k : Nat} {p : Plan} {h : Memory} {big : Bool} {e : Element} {le : Bool} {b : Block}

theorem has_key (small : k < Arrays.maxLength) :
    (base p big).has h owner (indexKey k) = some (.normal (p.read big h k).isSome,h) := by
  change hasSlot p big h owner (indexKey k) = _
  rw [hasSlot,Arrays.indexKey_parses small]
  rfl

theorem get_key (small : k < Arrays.maxLength) :
    (base p big).get h owner (indexKey k) =
      some (.normal ((p.read big h k).getD .undef),h) := by
  change getSlot p big h owner (indexKey k) = _
  rw [getSlot,Arrays.indexKey_parses small]
  refine repack (x:=()) rfl ?_
  rw [ite_eq_right (Arrays.indexKey_not_length small)];rfl

theorem probe (m : Method) (small : k < Arrays.maxLength) :
    ArraySearch.probe (base p big) m.probe h owner k =
      some (.normal (selected m (p.read big h k)),h) := by
  have read : ArraySearch.read (base p big) h owner (indexKey k) =
      some (.normal (some ((p.read big h k).getD .undef)),h) := by
    rw [ArraySearch.read,get_key small];rfl
  unfold ArraySearch.probe selected
  cases visit : m.probe with
  | includes => exact read
  | indexOf | lastIndexOf =>
    dsimp only
    rw [has_key small]
    cases val : p.read big h k with
    | none => rfl
    | some v =>
      rw [val] at read
      exact read

theorem absent (m : Method) :
    selected m none =
      match m with
      | .find | .findIndex | .findLast | .findLastIndex => some .undef
      | _ => none := by cases m <;> rfl

theorem numeric (image : Image e le (p.atState h.extra) b) :
    (base p (format e).big).get h owner lengthKey =
      some (.normal (ArrayFrom.index ((p.region.record e b).length.getD 0)),h) := by
  rw [length_read image];rfl

theorem exact_read (m : Method) (image : Image e le (p.atState h.extra) b)
    (small : k < Arrays.maxLength) :
    ArraySearch.probe (base p (format e).big) m.probe h owner k =
      some (.normal (selected m (concrete p.region e le b k)),h) := by
  rw [projected image]
  exact probe m small
end JsProof.Test262.IteratorResizeCallback
