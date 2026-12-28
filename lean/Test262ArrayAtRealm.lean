import Test262ArrayAtRead
import Test262ArrayZeroRealm

/-!
Projection for empty function and empty array conversions. The only
observation of a function's spelling is StringNumericLiteral failure.
After trimming it begins either with function or a comment before it.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayAt
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take text number Reader)
open IteratorCells (State Memory plain literal)
open IteratorCells.Read (array value)
open IteratorCells.Id (root source control expected repeated arrayCtor arrayProto global)
open Assign (lengthKey indexKey)
open ArrayThis.Read (returned)
open ArrayPrepare.Read (small endRaises)
open Iteration
open IteratorCopy.Read (endAssertion)
open IteratorBuild.Read (same)
open ArrayThis (checkedField checked_get methodId variableSlot)
open ArrayPrepare (functionProto callId)
open Assignments (ascii)

def countKey := key "valueOfCallCount"
def atKey := key "at"
def fnToString : Nat := 31
def fn : Object := {prototype := some functionProto}
def prototype :=
  let a := IteratorCells.arrayPrototype.put atKey (.data (.object methodId) true false true)
  let a := a.put Conversion.toStringKey (.data (.object ArrayZero.arrayText) true false true)
  a.put ArrayJoin.joinKey (.data (.object ArrayZero.joinId) true false true)

/-- Slots for ephemeral literals are reused only at sites where identity
cannot escape. The count slot is a private frame for a lexical binding. -/
def start (items : IteratorCells.Elements) (hook : Option Hook) : Memory :=
  let frame := match hook with
    | none => plain
    | some c => variableSlot plain countKey (num c.start)
  let h := ArrayZero.environment prototype (literal items) (literal []) frame
  let fns := plain.put (key "call") (.data (.object callId) true false true)
  let fns := fns.put Conversion.toStringKey (.data (.object fnToString) true false true)
  let h := h.setNode functionProto fns
  let h := h.setNode repeated fn
  let h := h.setNode control (plain.put Conversion.valueOfKey (.fresh (.object ArrayZero.ownNumber)))
  (h.allocate fn).2

theorem created (items : IteratorCells.Elements) (hook : Option Hook) (fit : items.length ≤ Arrays.maxLength) :
    (start items hook).node source = some (literal items) ∧
    Arrays.literal (some arrayProto) (items.map fun v => v.map Value.primitive) =
      some (literal items) ∧ (start items hook).node expected = some (literal []) :=
  ⟨rfl,IteratorCells.literal_ok fit,rfl⟩

def Argument.raw : Argument → V
  | .primitive d => .primitive d
  | .emptyArray => .object expected
  | .emptyFunction => .object repeated
  | .freshSymbol => .symbol 128
  | .effect => .object control

def call (hook : Option Hook) (h : Memory) (f self : V) (args : List V) :
    Option (Outcome State V) := do
  guard (args = [])
  if f = .object ArrayZero.inheritedNumber then return (.normal self,h)
  if self = .object expected ∧ f = .object ArrayZero.arrayText then
    return ← ArrayZero.toStringArray h
  if self = .object repeated ∧ f = .object fnToString then
    return (.normal (str "function() {}"),h)
  guard (self = .object control ∧ f = .object ArrayZero.ownNumber)
  let input ← hook
  let (_,t) ← IteratorMutate.increment h global countKey
  return (.normal (.primitive input.yields),t)

def numbers (hook : Option Hook) : Objects.Strings.Ops State :=
  let model := ArrayZero.numbers .array
  {model with conversion := {model.conversion with
    callable := fun _ f => decide (f = .object ArrayZero.inheritedNumber ∨
      f = .object ArrayZero.arrayText ∨ f = .object fnToString ∨
      f = .object ArrayZero.ownNumber)
    call := call hook}}

def convert (hook : Option Hook) (h : Memory) (v : V) :=
  (Objects.Strings.toNumber (numbers hook) h v).map (Outcome.map ArraySearch.truncate)

def ops (hook : Option Hook) : ArraySearch.Ops State :=
  ArraySearch.ordinary IteratorCells.invoke IteratorCells.box (convert hook)

theorem via_coercion {hook h v r} (ok : convert hook h v = some r) :
    ∃ z, Objects.Strings.Coerced (numbers hook) h v .number (numbers hook).codec.asNumber z ∧
      z.map ArraySearch.truncate = r := by
  obtain ⟨z,hit,eq⟩ := Assign.map_some ok
  exact ⟨z,Objects.Strings.coerce_iff.mp hit,eq⟩

theorem effect_call (input : Hook) (h : Memory) :
    call (some input) h (.object ArrayZero.ownNumber) (.object control) [] =
      (IteratorMutate.increment h global countKey).bind fun p =>
        some (.normal (.primitive input.yields),p.2) := by
  change (IteratorMutate.increment h global countKey).bind _ = _
  cases IteratorMutate.increment h global countKey <;> rfl

theorem converted_once {input h t v} (called :
    call (some input) h (.object ArrayZero.ownNumber) (.object control) [] =
      some (.normal v,t)) :
    v = .primitive input.yields ∧ ∃ old new,
      Indexed.read h global countKey = some (.primitive (.number old)) ∧
      Compound.ArithmeticNumber.sum old (.ofNat 1) = some new ∧
      Set IteratorCells.invoke h global countKey (.primitive (.number new)) (.object global)
        h.nodes.length (.normal true,t) := by
  rw [effect_call] at called
  obtain ⟨⟨_,_⟩,effect,last⟩ := unpack called
  cases last
  obtain ⟨_,_,read,add,_,write⟩ := IteratorMutate.increased effect
  exact ⟨rfl,_,_,read,add,write⟩

theorem function_numeric (rest : Text) :
    NumericText.evaluate (NumericText.parse (102::rest)) = some .nan ∧
    NumericText.evaluate (NumericText.parse (47::rest)) = some .nan := ⟨rfl,rfl⟩

theorem annex_numeric (rest : Text) :
    NumericText.evaluate (NumericText.parse (60::rest)) = some .nan ∧
    NumericText.evaluate (NumericText.parse (45::45::rest)) = some .nan ∧
    NumericText.evaluate (NumericText.parse (35::rest)) = some .nan := ⟨rfl,rfl,rfl⟩

theorem representative :
    NumericText.toNumber (ascii "function() {}") = some .nan := rfl

theorem fresh_symbol (hook : Option Hook) (h : Memory) (id : Nat) :
    convert hook h (.symbol id) = some (.typeError,h) := rfl
end JsProof.Test262.ArrayAt
