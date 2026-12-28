import Test262TypedRangeRead

/-!
Lookup, ValidateTypedArray and argument coercion. Empty ordinary
objects inherit valueOf and toString. The two methods return the
receiver and the unmodified Object tag respectively.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedRange
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArraySetup (factories)
open TypedArrayStates (Layout targetId target bufferId)
open ByteConversions (Column atIndex)
open DataViews (Bytes)
open TypedArrayIndex (Snapshot exactCell)
open TypedArrayResize (format)
open KeyedTable.Read (take word text datum Reader)
open Assignments (ascii)
open TypedCallback (Parts)
open TypedCallback.Read (binding raises simple same finish nat increment)
open TypedArrays.Ranges (Request Plan Ops Runs prepare live original)
open TypedSetGate (isBig)
open ArrayRange (Copy)

open TypedArrayFamily (projection address)
open TypedArrayBrands (Entry resolve enter)

def method : Entry := ⟨4,.prototype,"copyWithin",2,.validate⟩
def filler : Entry := ⟨7,.prototype,"fill",1,.validate⟩

def Lookup (name : String) (m : Entry) (l : Layout) (cap : TypedArrays.Capacity) :=
  let h := projection l.kind .prototype (.named name)
  let k := TypedArrayProperties.propertyKey (.named name)
  (∀ fn : Calls Unit, Get fn h (address .prototype l.kind) k target 2
    (.normal (.object m.id),h)) ∧
  ∀ args, TypedArrayBrands.call (l.store cap) (.object m.id) target args =
    enter (l.store cap) target args .validate

theorem copy_lookup (l : Layout) (cap : TypedArrays.Capacity) :
    Lookup "copyWithin" method l cap := by
  have installed : resolve .prototype "copyWithin" = some method := rfl
  exact ⟨(TypedArrayStates.inherited_method installed l cap []).1,
    fun xs => (TypedArrayStates.inherited_method installed l cap xs).2⟩

theorem fill_lookup (l : Layout) (cap : TypedArrays.Capacity) : Lookup "fill" filler l cap := by
  have installed : resolve .prototype "fill" = some filler := rfl
  exact ⟨(TypedArrayStates.inherited_method installed l cap []).1,
    fun xs => (TypedArrayStates.inherited_method installed l cap xs).2⟩

inductive Event where
  | valueOf | tag
  deriving Repr, DecidableEq

abbrev Memory := Heap (List Event)

def root : Object :=
  (({} : Object).put Conversion.valueOfKey (.data (.object 1) true false true)).put
    Conversion.toStringKey (.data (.object 2) true false true)

def start : Memory := ⟨[root,{},{},{},{prototype:=some 0}],[]⟩

def emit (h : Memory) (evt : Event) : Memory := {h with extra:=evt::h.extra}

def call : Calls (List Event) := fun fn self args h =>
  if args = [] ∧ self = .object blank then
    if fn = 1 then (.normal self,emit h .valueOf)
    else if fn = 2 then (.normal (str "[object Object]"),emit h .tag)
    else (.typeError,h)
  else (.typeError,h)

def ordinary : Conversion.Operations (List Event) where
  get h i k := get call h i k (.object i) h.nodes.length
  callable _ v := decide (v = .object 1 ∨ v = .object 2)
  call h v self args := do
    let .object i := v | none
    return call i self args h

variable {S : Type}

def numeric (x : Datum) (h : Heap S) : Option (Outcome S Number) := do
  match ← TypedArrayWrite.scalar false x with
  | .normal (.number n) => return (.normal n,h)
  | .typeError => return (.typeError,h)
  | _ => none

def operations (size : Heap S → Option Nat) (coerce : Conversion.Operations S)
    (big : Bool) : Ops S where
  check := size
  number h v := Outcome.after (TypedPrimitive.raw coerce Symbols.Constant.toPrimitive.id h v) numeric
  scalar h v := Outcome.after (TypedPrimitive.raw coerce Symbols.Constant.toPrimitive.id h v)
    fun x t => do return (← TypedArrayWrite.scalar big x,t)

def machine (k : Family) (n : Nat) := operations (fun _ => some n) ordinary (isBig k)

theorem object_number (k : Family) (n : Nat) :
    (machine k n).number start (.object blank) =
      some (.normal .nan,emit (emit start .valueOf) .tag) := by rfl

theorem object_primitive :
    Conversion.Exotic.Converts ordinary Symbols.Constant.toPrimitive.id start (some .number)
      (.object blank) (.normal (str "[object Object]"),emit (emit start .valueOf) .tag) :=
  Conversion.Exotic.run_iff.mp rfl
end JsProof.Test262.TypedRange
