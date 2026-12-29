import Test262TypedImmutableSetSyntax
import Test262TypedImmutableIndex
import ObjectExoticPrimitive
import ObjectCompoundOrder
import Test262SymbolIdentity

/-!
Use the standard string-hinted ToPrimitive path, including the initial
lookup of @@toPrimitive. Object keys and assigned objects have distinct
methods. The log is a dense list in chronological order. Diagnostic repr
exits on object types before isNegativeZero or string concatenation.
Object identities 0..3 belong to the immutable factory, 4 denotes the
child, 5 and 6 the two spies, 7..10 their callable methods.
A direct assignment cannot observe the child.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedImmutableSet
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrays.Immutable (Protection)
open TypedArrayFamily (Family Features Factory Visits)
open TypedArrayIndex (Classified Snapshot Valid)
open TypedArrayWrite (fromView fromHeap)
open ByteConversions (Column atIndex)
open Assignments (ascii)
open Assign (indexKey)

def prop (x : V) := Descriptor.data x true false false

def child (x y : V) : Object :=
  {prototype := some 3,properties := [(indexKey 2,prop x),(indexKey 3,prop y)]}

def spy (f : Nat) : Object := {properties :=
  [(Conversion.toStringKey,.fresh (.object f)),(Conversion.valueOfKey,.fresh (.object (f+1)))]}

def realm (log : Column) (x y : V) : Heap Column :=
  ⟨[{}, {}, {}, {}, child x y, spy 7, spy 9, {}, {}, {}, {}],log⟩

def base (log : Column) := realm log .undef .undef

def note (f : Nat) : Datum :=
  .text (ascii (match f with | 7 => "key toString" | 8 => "key valueOf"
                             | 9 => "value toString" | _ => "value valueOf"))

def calls : Calls Column := fun f this args h =>
  if (f = 7 ∨ f = 8) ∧ this = .object 5 ∧ args = [] ∨
     (f = 9 ∨ f = 10) ∧ this = .object 6 ∧ args = [] then
    (.normal (.primitive (.text [48])),{h with extra := h.extra ++ [note f]})
  else (.typeError,h)

def methods : Conversion.Operations Column where
  get h i k := Objects.get calls h i k (.object i) 1
  callable _ v := match v with
    | .object f => decide (7 ≤ f ∧ f ≤ 10)
    | _ => false
  call h f this args := match f with
    | .object i => some (calls i this args h)
    | _ => none

def asKey : V → Option Key
  | .primitive (.text s) => some (.string s)
  | .primitive (.number n) => (NumberText.render n).map Key.string
  | _ => none

def Turn (raw : V) (log : Column) (k : Key) (after : Column) : Prop :=
  ∃ v, Conversion.Exotic.Converts methods Symbols.Constant.toPrimitive.id (base log)
    (some .string) raw (.normal v,base after) ∧ asKey v = some k

def Input.code : Input → Code
  | .string k | .number k => k
  | .spy => .first

def Input.push (log : Column) : Input → Column
  | .spy => log ++ [note 7]
  | _ => log

def Input.accept : Input → Bool
  | .number k => k.numeric.isSome
  | _ => true

def Input.raw : Input → V
  | .string k => .primitive (.text k.units)
  | .number k => .primitive (.number (.ofNat (k.numeric.getD 0)))
  | .spy => .object 5

theorem Input.key {q : Input} (ok : q.accept = true) (log : Column) :
    Turn q.raw log q.code.key (q.push log) := by
  cases q with
  | string k => exact ⟨.primitive (.text k.units),rfl,rfl⟩
  | number k =>
    cases look : k.numeric with
    | none => rw [accept,look] at ok; cases ok
    | some i =>
      rw [raw,look]
      refine ⟨.primitive (.number (.ofNat i)),rfl,?_⟩
      rw [asKey,Code.printed look]
      rfl
  | spy =>
    exact ⟨.primitive (.text [48]),Conversion.Exotic.run_iff.mp rfl,rfl⟩

theorem Input.restore (q : Input) (log : Column) :
    (q.push log).take log.length = log := by
  cases q with
  | string | number => exact List.take_length
  | spy => exact List.take_left

theorem child_absent (k : Code) (x y : V) : (child x y).own k.key = none := by
  cases k <;> rfl

theorem initial_child :
    let parent : Object := {prototype := some 3}
    (Properties.define parent (indexKey 2) {writable := some true}).bind
      (fun o => Properties.define o (indexKey 3) {writable := some true}) =
      some (child .undef .undef) := rfl
end JsProof.Test262.TypedImmutableSet
