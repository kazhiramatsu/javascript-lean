import Test262IteratorResizeSliceCall

/-!
Capture length before converting either argument. The callback slot
is checked in the actual current heap, including on a second invocation.
The one-shot marker is scoped to the call, leaving all heap nodes intact.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorResizeSlice
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Iteration
open TypedArrays (Element)
open DataViews (zeros)
open Resizable (Block)
open TypedArrayResize (format)
open IteratorResize (Buffer Region Name Image owner extent)
open IteratorResizeCallback (State Memory Plan initial emitted cells concrete)
open IteratorStable (Rule Write Mutation)
open IteratorSearch (Edit argument start update)
open KeyedTable.Read (take text word datum Reader Atom number)
open IteratorResize.Read (nat name width)
open Assign (lengthKey indexKey)
open IteratorResizeCallback (normalize)
open IteratorResizeCallback.Read (same compare items)

def linked (h : Memory) :=
  decide (Indexed.read (reset h) argument (.symbol Symbols.Constant.toPrimitive.id) =
    some .undef ∧ Indexed.read (reset h) argument Conversion.valueOfKey =
      some (.object IteratorSearch.closure))

def Converted (a : Edit) (h : Memory) :=
  Conversion.Exotic.Converts a.methods Symbols.Constant.toPrimitive.id (reset h)
    (some .number) (.object argument) (.normal (.primitive (.number a.value)),update (reset h))

variable {h : Memory}

theorem connected (ok : linked h = true) (a : Edit) : Converted a h := by
  obtain ⟨absent,callback⟩ := of_decide_eq_true ok
  have sym := Indexed.get_data absent IteratorSearch.inert
  have hook := Indexed.get_data callback IteratorSearch.inert
  have called : a.methods.call (reset h) (.object IteratorSearch.closure) (.object argument) [] =
      some (.normal (.primitive (.number a.value)),update (reset h)) := rfl
  exact Conversion.Exotic.FromObject.fallback (ops:=a.methods) (get_iff.mp sym) rfl
    (.immediate (.called (get_iff.mp hook) rfl called))

theorem converted {a : Edit} (ok : Converted a h) :
    a.convert (reset h) (.object argument) =
      some (.normal (ArraySearch.truncate a.value),update (reset h)) := by
  rw [Edit.convert,Conversion.Exotic.run_iff.mpr ok]
  rfl

def Case.input (c : Case) (s : Buffer) : Input := ⟨c.region,s,some c.edit⟩

def Query.startPos (q : Query) (a : Edit) := ArraySearch.truncate (q.first.getD a.value)

def Query.endPos (q : Query) (a : Edit) : ArraySearch.Offset :=
  if q.first.isSome then ArraySearch.truncate a.value else .natural 0

def Query.cut (q : Query) : ArrayEdit.Request := ⟨.slice,.object owner,q.args⟩

variable {c : Case} {s : Buffer} {b : Block} {le : Bool} {e : Element}

def Captured (c : Case) (e : Element) (s : Buffer) (h : Memory) (b : Block) (q : Query) :=
  let ops := (c.input s).ops (format e).big
  let len := ((c.region.record e b).length.getD 0)
  ArrayEdit.prepare ops (reset h) q.cut =
    ArrayEdit.allocate ops (update (reset h)) q.cut owner len (q.startPos c.edit) (q.endPos c.edit)

theorem short (image : Image e le s b) (r : Region) :
    (r.record e b).length.getD 0 ≤ ArraySearch.limit := by
  rw [IteratorResizeCallback.length_read image]
  apply Nat.le_trans _ (Nat.le_trans image.bound (show 8 ≤ ArraySearch.limit from by decide))
  unfold cells
  cases hit : r.length s.size with
  | none => exact Nat.zero_le _
  | some _ => exact Nat.le_trans (Nat.le_add_left ..) (IteratorResize.room hit)

theorem captured (image : Image e le s b) (ok : Converted c.edit h) (q : Query) :
    Captured c e s h b q := by
  let ops := (c.input s).ops (format e).big
  let len := (c.region.record e b).length.getD 0
  have got : ArrayEdit.measure ops (reset h) owner =
      some (.normal (ArraySearch.truncate (.ofNat len)),reset h) := by
    rw [ArrayEdit.measured (length (a:=c.input s) image h)]
    rfl
  have effect : ops.base.convert (reset h) (.object argument) =
      some (.normal (ArraySearch.truncate c.edit.value),update (reset h)) := converted ok
  unfold Captured
  dsimp only
  rcases q with ⟨arg,want⟩
  cases arg with
  | none =>
    have last : ArrayEdit.remaining ops (update (reset h)) (Query.cut ⟨none,want⟩) =
        some (.normal (.natural 0),update (reset h)) := rfl
    rw [ArrayEdit.captured (r:=Query.cut ⟨none,want⟩) (i:=owner) (t:=reset h) rfl got effect last,
      ArraySearch.length_nat (short image c.region)]
    rfl
  | some x =>
    have first : ops.base.convert (reset h) (.primitive (.number x)) =
        some (.normal (ArraySearch.truncate x),reset h) := rfl
    have last : ArrayEdit.remaining ops (reset h) (Query.cut ⟨some x,want⟩) =
        some (.normal (ArraySearch.truncate c.edit.value),update (reset h)) := effect
    rw [ArrayEdit.captured (r:=Query.cut ⟨some x,want⟩) (i:=owner) (t:=reset h) rfl got first last,
      ArraySearch.length_nat (short image c.region)]
    rfl
end JsProof.Test262.IteratorResizeSlice
