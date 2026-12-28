import Test262ArrayZeroRead

/-!
A zero-length array still looks up Array.prototype.join through
Array.prototype.toString. A supported empty join returns the empty
text, then ToNumber yields positive zero.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayZero
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text datum Reader)
open IteratorCopy.Read (endAssertion)
open IteratorBuild.Read (same)
open IteratorCells (State Memory plain literal realm)
open IteratorCells.Read (binding)
open IteratorCells.Id (root source global mapFn control expected repeated)
open ArrayCallback (Method Invocation Trail)
open Assign (lengthKey indexKey)
open Iteration
open Assignments (ascii)

open ArrayThis (methodName methodId variableSlot)
open IteratorCells.Id (arrayProto arrayCtor)
open ArrayThis.Read (bool eq3 header returned initBool method)
open ArrayPrepare.Read (small assertTrue)
open IteratorCells.Read (value elements)
open IteratorMutate (setValue assigned)
open ArrayThis (checkedField checked_get)
open ArrayCallback.Gap (Replayed)
open ArrayPrepare (installed available functionProto callId)
open ArrayInherited (spawn child ctor lookup)
abbrev Reply := Outcome State V
def ownNumber := 25
def ownText := 26
def inheritedNumber := 27
def arrayText := 28
def joinId := 29
def intrinsic := 30
def accessedKey := key "accessed"

def arrayOps : ArrayJoin.Ops State :=
  ⟨(IteratorCells.callback .undef).base,fun _ _ => none⟩

def join (h : Memory) (self : V) : Option Reply :=
  (ArrayJoin.invoke arrayOps h self .undef 0).map
    (Outcome.map fun s => Value.primitive (.text s))

def dispatch : ArrayJoin.Dispatch State where
  base := arrayOps.base
  callable _ v := decide (v = .object joinId)
  intrinsic := .object intrinsic
  call h f self args := if f = .object joinId ∧ args = [] then join h self else none

def toStringArray (h : Memory) := ArrayJoin.stringify dispatch h (.object expected)

theorem joined {h self r} (ok : join h self = some r) :
    ∃ raw, ArrayJoin.Executes arrayOps h self .undef raw 0 ∧
      r = raw.map (fun x => Value.primitive (.text x)) := by
  obtain ⟨raw,ran,eq⟩ := Assign.map_some ok
  obtain ⟨work,steps,bound⟩ := ArrayJoin.invoke_iff.mp ran
  have zero := Nat.eq_zero_of_le_zero bound
  cases zero
  exact ⟨_,steps,eq.symm⟩

theorem via_join {h : Memory} {r}
    (found : Get IteratorCells.invoke h expected ArrayJoin.joinKey (.object expected)
      h.nodes.length (.normal (.object joinId),h))
    (ok : toStringArray h = some r) :
    ArrayJoin.Stringifies dispatch h (.object expected) r ∧ join h (.object expected) = some r := by
  refine ⟨ArrayJoin.stringify_iff.mp ok,?_⟩
  have boxed : ArraySearch.toObject dispatch.base h (.object expected) =
    some (.normal expected,h) := rfl
  have hit : dispatch.base.get h expected ArrayJoin.joinKey =
    some (.normal (.object joinId),h) := get_iff.mp found
  rw [toStringArray,ArrayJoin.selected boxed hit rfl] at ok
  exact ok

def Width.raw : Width → V
  | .primitive d => .primitive d
  | _ => .object expected

def Width.object : Width → Object
  | .primitive _ => plain
  | .array => literal []
  | .numberObject _ => plain.put Conversion.valueOfKey (.fresh (.object ownNumber))
  | .textObject _ => plain.put Conversion.toStringKey (.fresh (.object ownText))

def Width.dispatch (w : Width) (h : Memory) (fn : V) : Option Reply := do
  if fn = .object inheritedNumber then return (.normal (.object expected),h)
  match w with
  | .numberObject n =>
    guard (fn = .object ownNumber)
    return (.normal (num n),h)
  | .textObject s =>
    guard (fn = .object ownText)
    return (.normal (.primitive (.text s)),h)
  | .array =>
    guard (fn = .object arrayText)
    toStringArray h
  | _ => none

def numbers (w : Width) : Objects.Strings.Ops State where
  codec := ⟨fun _ => none,fun _ => none,NumericText.toNumber⟩
  conversion :=
    { get := fun h i k => Objects.get IteratorCells.invoke h i k (.object i) h.nodes.length
      callable := fun _ fn => decide (fn = .object inheritedNumber ∨ fn = .object ownNumber ∨
        fn = .object ownText ∨ fn = .object arrayText)
      call := fun h fn self args =>
        if self = .object expected ∧ args = [] then w.dispatch h fn else none }
  toPrimitive := Symbols.Constant.toPrimitive.id
  isRegExp _ _ := none

def convert (w : Width) (h : Memory) (v : V) :=
  (Objects.Strings.toNumber (numbers w) h v).map (Outcome.map ArraySearch.truncate)

theorem via_coercion {w h v r} (ok : convert w h v = some r) :
    ∃ z, Objects.Strings.Coerced (numbers w) h v .number (numbers w).codec.asNumber z ∧
      z.map ArraySearch.truncate = r := by
  obtain ⟨z,hit,eq⟩ := Assign.map_some ok
  exact ⟨z,Objects.Strings.coerce_iff.mp hit,eq⟩

set_option exponentiation.threshold 4096 in
theorem empty_number : NumericText.toNumber [] = some .posZero := by decide +kernel
end JsProof.Test262.ArrayZero
