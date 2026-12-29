import Test262TypedRelativeSyntax
import Test262TypedRangeRealm
import Test262CompoundNumbers
import ObjectTypedRelative
import ObjectArrayJoin
import ObjectArrayJoinDispatch
import ObjectArrayCreate

/-!
Keep the count in a private binary64 cell. The argument is converted
through the ordinary heap and the @@toPrimitive-aware conversion
protocol. Empty arrays use the actual zero-length join. Function source
is observed only through StringNumericLiteral rejection.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedRelative
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text datum Reader)
open Assignments (ascii)
open TypedCallback (Parts)
open TypedCallback.Read (same)

set_option exponentiation.threshold 4096

abbrev State := Number
abbrev Memory := Heap State
def arrayProto := 2
def source := 3

def literal (items : Elements) :=
  Arrays.build (some arrayProto) items.length (items.map fun v => v.map Objects.Value.primitive)

theorem literal_ok {items : Elements} (fit : items.length ≤ Arrays.maxLength) :
    Arrays.literal (some arrayProto) (items.map fun v => v.map Objects.Value.primitive) =
      some (literal items) := by
  rw [Arrays.literal,List.length_map,ite_eq_left fit]
  rfl

def start (items : Elements) (hook : Option Hook) : Memory :=
  let root := ({} : Object).put Conversion.valueOfKey (.data (.object 1) true false true)
  let sample := ({prototype:=some 0} : Object).put Conversion.valueOfKey (.fresh (.object 10))
  let proto := ({prototype:=some 0} : Object).put Conversion.toStringKey (.data (.object 6) true false true)
  let proto := proto.put ArrayJoin.joinKey (.data (.object 8) true false true)
  let fn := ({prototype:=some 0} : Object).put Conversion.toStringKey (.data (.object 7) true false true)
  ⟨[root,{},proto,literal items,literal [],fn,{},{},{},sample,{}],.ofNat ((hook.map Hook.start).getD 0)⟩

theorem created (items : Elements) (hook : Option Hook) (fit : items.length ≤ Arrays.maxLength) :
    (start items hook).node source = some (literal items) ∧
    Arrays.literal (some arrayProto) (items.map fun v => v.map Objects.Value.primitive) =
      some (literal items) ∧ (start items hook).node 4 = some (literal []) :=
  ⟨rfl,literal_ok fit,rfl⟩

def Argument.raw : Argument → V
  | .primitive d => .primitive d
  | .emptyArray => .object 4
  | .emptyFunction => .object 5
  | .freshSymbol => .symbol 128
  | .effect => .object 9

def unused : Calls State := fun _ _ _ h => (.typeError,h)

def join : ArrayJoin.Ops State where
  base := {
    get := fun h i k => get unused h i k (.object i) h.nodes.length
    box := fun _ _ => none
    has := fun _ _ _ => none
    convert := fun h v => do
      let .primitive (.number n) := v | none
      return (.normal (ArraySearch.truncate n),h)
  }
  text := fun _ _ => none

def call (hook : Option Hook) (h : Memory) (fn self : V) (args : List V) :
    Option (Outcome State V) := do
  guard (args = [])
  if fn = .object 1 then return (.normal self,h)
  if self = .object 4 ∧ fn = .object 6 then
    let (.normal (.object 8),t) ← get unused h 4 ArrayJoin.joinKey self h.nodes.length | none
    let (.normal units,u) ← ArrayJoin.invoke join t self .undef 0 | none
    return (.normal (.primitive (.text units)),u)
  if self = .object 5 ∧ fn = .object 7 then return (.normal (str "function() {}"),h)
  guard (self = .object 9 ∧ fn = .object 10)
  let bound ← hook
  let next ← Compound.ArithmeticNumber.sum h.extra (.ofNat 1)
  return (.normal (.primitive bound.yields),{h with extra:=next})

def operations (hook : Option Hook) : Conversion.Operations State where
  get h i k := get unused h i k (.object i) h.nodes.length
  callable _ f := decide (f = .object 1 ∨ f = .object 6 ∨ f = .object 7 ∨ f = .object 10)
  call := call hook

def convert (hook : Option Hook) (h : Memory) (v : V) :=
  ((TypedRange.operations (fun _ => none) (operations hook) false).number h v).map
    (Outcome.map ArraySearch.truncate)

def observed (h : Memory) : Option Nat → Bool
  | none => true
  | some n => decide (h.extra = .ofNat n)

theorem counts {h : Memory} {hook : Hook} {next : Number}
    (tick : Compound.ArithmeticNumber.sum h.extra (.ofNat 1) = some next) :
    call (some hook) h (.object 10) (.object 9) [] =
      some (.normal (.primitive hook.yields),{h with extra:=next}) := by
  change (Compound.ArithmeticNumber.sum h.extra (.ofNat 1)).bind _ = _
  rw [tick];rfl

theorem empty (items : Elements) (flag : Option Hook) :
    ArrayJoin.Executes join (start items flag) (.object 4) .undef
      (.normal [],start items flag) 0 := by
  exact .ready (p:=⟨4,0,[44]⟩) (t:=start items flag) rfl (.done (by decide))

theorem function_numeric (tail : Text) :
    NumericText.evaluate (NumericText.parse (102::tail)) = some .nan ∧
    NumericText.evaluate (NumericText.parse (47::tail)) = some .nan := ⟨rfl,rfl⟩

theorem representative : NumericText.toNumber (ascii "function() {}") = some .nan := rfl

theorem fresh_symbol (hook : Option Hook) (h : Memory) (id : Nat) :
    convert hook h (.symbol id) = some (.typeError,h) := rfl
end JsProof.Test262.TypedRelative
