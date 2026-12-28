import Test262ArrayOffsetSetup

/-!
ToNumber first consults the well-known exotic method, then ordinary
valueOf and toString. The marked first method sets a global and
returns a new object. The second method sets the other global.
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

abbrev Reply := Outcome State V

def Marks.call (m : Marks) (h : Memory) (fn : V) : Option Reply := do
  if fn = .object ownNumber then
    let t ← setValue h global numericKey (flag m.numeric)
    let (i,u) := t.allocate plain
    return (.normal (.object i),u)
  guard (fn = .object ownText)
  return (.normal (.primitive (.text m.reply)),← setValue h global stringKey (flag m.string))

def Marks.methods (m : Marks) : Conversion.Operations State where
  get h i k := get IteratorCells.invoke h i k (.object i) h.nodes.length
  callable _ v := decide (v = .object ownNumber ∨ v = .object ownText)
  call h fn self args := if self = .object expected ∧ args = [] then m.call h fn else none

def Size.numbers : Size → Objects.Strings.Ops State
  | .ordinary w => ArrayZero.numbers w
  | .marked m => {ArrayZero.numbers .array with conversion := m.methods}

def Size.convert (w : Size) (h : Memory) (v : V) :=
  (Objects.Strings.toNumber w.numbers h v).map (Outcome.map ArraySearch.truncate)

def Size.ops (w : Size) := ArraySearch.ordinary IteratorCells.invoke IteratorCells.box w.convert

def Marks.start (m : Marks) := record (.marked m)
def Marks.first (m : Marks) (xs : List (Nat × Item)) :=
  (m.start xs).setNode global (variableSlot (Size.marked m).globals numericKey (flag m.numeric))
def Marks.next (m : Marks) (xs : List (Nat × Item)) := ((m.first xs).allocate plain).2
def Marks.final (m : Marks) (xs : List (Nat × Item)) :=
  let g := variableSlot (Size.marked m).globals numericKey (flag m.numeric)
  (m.next xs).setNode global (variableSlot g stringKey (flag m.string))

variable {w : Size} {v : V} {h : Memory} {out : Outcome State ArraySearch.Offset}
  {q : ArraySearch.Query State} {t : Memory} {r : Request}

theorem Size.plain (w : Size) : ArraySearch.Gap.Plain w.ops :=
  ⟨IteratorCells.invoke,IteratorCells.box,w.convert,rfl⟩

theorem via_number (ok : w.convert h v = some out) :
    ∃ z, Objects.Strings.Coerced w.numbers h v .number w.numbers.codec.asNumber z ∧
      z.map ArraySearch.truncate = out := by
  obtain ⟨_,hit,eq⟩ := Assign.map_some ok
  exact ⟨_,Objects.Strings.coerce_iff.mp hit,eq⟩

theorem before_indices (ok : ArraySearch.prepare w.ops h r = some (.normal q,t)) :
    ∃ i u raw a x b, ArraySearch.toObject w.ops h r.receiver = some (.normal i,u) ∧
      Get IteratorCells.invoke u i lengthKey (.object i) u.nodes.length (.normal raw,a) ∧
      Objects.Strings.Coerced w.numbers a raw .number w.numbers.codec.asNumber (.normal x,b) ∧
      ArraySearch.Started w.ops r i b (ArraySearch.toLength (ArraySearch.truncate x)) q t := by
  obtain ⟨_,_,_,_,_,_,box,read,conv,last⟩ := ArraySearch.measured_iff.mp ok
  obtain ⟨⟨status,_⟩,coerced,eq⟩ := via_number (w:=w) conv
  cases status with
  | normal =>
    cases eq
    exact ⟨_,_,_,_,_,_,box,get_iff.mpr read,coerced,last⟩
  | _ => cases eq
end JsProof.Test262.ArrayOffset
