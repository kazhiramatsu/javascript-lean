import Test262ArrayOffsetRead

/-!
A generic receiver can be a plain record or a fresh array literal.
Script this aliases the global object in both modes. The offset case
instead captures the identity of a newly constructed RegExp object.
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

abbrev Pair := ObjectId × Memory

def methodRef : Method → Nat
  | .indexOf => methodId
  | .lastIndexOf => 31
  | .includes => callId

def prototype :=
  let a := IteratorCells.arrayPrototype.put (key "indexOf")
    (.data (.object (methodRef .indexOf)) true false true)
  let a := a.put (key "lastIndexOf") (.data (.object (methodRef .lastIndexOf)) true false true)
  let a := a.put Conversion.toStringKey (.data (.object arrayText) true false true)
  a.put ArrayJoin.joinKey (.data (.object joinId) true false true)

def numericKey := key "valueOfAccessed"
def stringKey := key "toStringAccessed"
def savedKey := key "i"

def Size.globals : Size → Object
  | .ordinary _ => plain
  | .marked _ =>
    variableSlot (variableSlot plain stringKey (flag false)) numericKey (flag false)

def Size.object : Size → Object
  | .ordinary w => w.object
  | .marked _ =>
    (plain.put Conversion.toStringKey (.fresh (.object ownText))).put
      Conversion.valueOfKey (.fresh (.object ownNumber))

def Size.raw : Size → V
  | .ordinary w => w.raw
  | .marked _ => .object expected

def Size.realm (w : Size) (o g : Object) :=
  let h := ArrayZero.environment prototype o w.object g
  (h.allocate ArrayHost.freshFn).2

def Item.read (target : ObjectId) : Item → V
  | .atom x => .primitive x
  | .target => .object target

def Receiver.target : Receiver → ObjectId
  | .position => control
  | _ => global

def table (w : Size) (xs : List (Nat × Item)) : Object :=
  let entries := xs.foldl (fun o x => o.put (indexKey x.1) (.fresh (x.2.read global))) plain
  entries.put lengthKey (.fresh w.raw)

def record (w : Size) (xs : List (Nat × Item)) : Memory :=
  w.realm (table w xs) w.globals

def regexpProto := 32
def regexpCtor := 33
def regexpObject :=
  Object.put {prototype:=some regexpProto} (key "lastIndex") (.data (num 0) true false false)

def regexpBase (size : Size) : Memory :=
  let h := ((size.realm plain plain).allocate plain).2
  (h.allocate (ArrayHost.freshFn.put (key "prototype")
    (.data (.object regexpProto) false false false))).2

def regexp (size : Size) : Option Memory := do
  let h := regexpBase size
  guard (checkedField h regexpCtor (key "prototype") (.object regexpProto))
  return h.setNode control regexpObject

def direct (h : Memory) (xs : List Item) : Option Pair := do
  let items := xs.map fun x => some (x.read control)
  return h.allocate (← Arrays.literal (some arrayProto) items)

variable {w : Size} {xs : List (Nat × Item)} {ys : List Item}
  {i : ObjectId} {h t : Memory}

theorem table_length (w : Size) (xs : List (Nat × Item)) :
    Get IteratorCells.invoke (record w xs) source lengthKey (.object source)
      (record w xs).nodes.length (.normal w.raw,record w xs) :=
  ⟨_,Search.own (o:=table w xs) (n:=31) rfl (Object.own_put ..),.data⟩

theorem pattern_object (ok : regexp w = some h) :
    Get IteratorCells.invoke (regexpBase w) regexpCtor (key "prototype") (.object regexpCtor)
      (regexpBase w).nodes.length (.normal (.object regexpProto),regexpBase w) ∧
    h.node control = some regexpObject ∧ regexpObject.prototype = some regexpProto ∧
    control ≠ expected := by
  obtain ⟨_,hit,done⟩ := unpack ok
  cases done
  exact ⟨checked_get (guarded hit),rfl,rfl,by decide⟩

theorem direct_literal (ok : direct h ys = some (i,t)) :
    ∃ o, Arrays.literal (some arrayProto) (ys.map fun x => some (x.read control)) = some o ∧
      h.node i = none ∧ t.node i = some o ∧
      Arrays.lengthOf o = some (ys.length,true) ∧
      ∀ j old, h.node j = some old → t.node j = some old := by
  obtain ⟨o,made,done⟩ := unpack ok
  cases done
  have len := (Arrays.literal_length made).1
  rw [List.length_map] at len
  exact ⟨_,made,h.allocate_fresh o,h.node_allocate o,len,
    fun _ _ hit => Heap.allocate_preserves hit o⟩
end JsProof.Test262.ArrayOffset
