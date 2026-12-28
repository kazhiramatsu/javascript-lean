import Test262TypedRangeReturnRead
import ObjectUpdate
import Test262Reflexivity
import Test262CompoundNumbers

/-!
The only captured binding is a mutable Number or BigInt, initialized
before the call. Postfix increment computes the new value using the
same numeric kind, stores it and returns the earlier primitive.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedRangeReturn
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

open TypedRange (operations Lookup method filler copy_lookup fill_lookup Roster roster)
open TypedArraySetup (tracks plan perform maximum selected_mutable Detached)
open TypedArrays (Capacity validate)

open TypedCallbackLength (Shadow Installation installation)
open TypedColumn (Writes Normalized)
open TypedRange (bounded)
open TypedRangeDetach (Prepared ready active)
open DataViews (History Admits replay)

def Source.values (k : Family) : Source → Column
  | .direct => []
  | .array xs => xs
  | .count n => List.replicate n (TypedRange.literal k 0)

def Source.choose (f : Factory) : Source → Factory
  | .direct => .passthrough
  | _ => f

def Source.size : Source → Nat
  | .direct => 0
  | .array xs => xs.length
  | .count n => n

def Source.check (k : Family) : Source → Bool
  | .direct => true
  | .array xs => xs.all (fun x => bounded k x 11)
  | .count _ => true

theorem values_size (s : Source) (k : Family) : (s.values k).length = s.size := by
  cases s <;> first | rfl | exact List.length_replicate

theorem chosen (s : Source) {f : Factory} {flags : Features}
    (visit : f ∈ factories .mutable flags) : s.choose f ∈ factories .mutable flags := by
  cases s with
  | direct => change Factory.passthrough ∈ factories .mutable flags;obtain ⟨a,b,c⟩ := flags;cases a <;> cases b <;> cases c <;> decide
  | _ => exact visit

structure State where
  variableValue : V
  calls : Nat := 0
  deriving DecidableEq

abbrev Memory := Heap State

def start (v : V) : Memory :=
  let o := ({prototype:=some 0} : Object).put Conversion.valueOfKey (.fresh (.object incrementer))
  ⟨[{},o,{}],⟨v,0⟩⟩

def Observation.before : Observation → V
  | .sameObject => .undef
  | .incremented x .. => .primitive x

def Observation.after : Observation → State
  | .sameObject => ⟨.undef,0⟩
  | .incremented _ y .. => ⟨.primitive y,1⟩

def Observation.check (k : Family) : Observation → Bool
  | .sameObject => true
  | .incremented x .. => bounded k x 11

def incrementOp : Objects.Update.Operation := ⟨.inc,.after⟩

def call : Calls State := fun fn self args h =>
  if fn = incrementer ∧ self = .object holder ∧ args = [] then
    let old := h.extra.variableValue
    match Objects.Update.adjust Compound.ArithmeticNumber.sum .inc old with
    | some v =>
      let t := {h with extra:=⟨v,h.extra.calls+1⟩}
      (.normal (incrementOp.returned old v),t)
    | none => (.typeError,h)
  else (.typeError,h)

def coercion : Conversion.Operations State where
  get h i k := get call h i k (.object i) h.nodes.length
  callable _ v := decide (v = .object incrementer)
  call h v self args := do
    let .object i := v | none
    return call i self args h

def machine (k : Family) (size : Option Nat) :=
  operations (fun _ => size) coercion (isBig k)

theorem old_once {x : Datum} {y : V}
    (adjust : Objects.Update.adjust Compound.ArithmeticNumber.sum .inc (.primitive x) = some y) :
    Conversion.Exotic.Converts coercion Symbols.Constant.toPrimitive.id (start (.primitive x))
      (some .number) (.object holder)
      (.normal (.primitive x),{(start (.primitive x)) with extra:=⟨y,1⟩}) := by
  let h := start (.primitive x)
  let t : Memory := {h with extra:=⟨y,1⟩}
  have invoked : call incrementer (.object holder) [] h = (.normal (.primitive x),t) := by
    unfold call
    rw [ite_eq_left ⟨rfl,rfl,rfl⟩]
    dsimp only [h,start]
    rw [adjust]
    rfl
  refine Conversion.Exotic.FromObject.fallback (method:=.undef) (t:=h) rfl rfl
    (Conversion.Ordinary.immediate ?_)
  refine Conversion.Attempts.called (v:=.object incrementer) (t:=h)
    (out:=(.normal (.primitive x),t)) rfl rfl ?_
  exact congrArg some invoked

theorem big_once (n : Int) :
    Conversion.Exotic.Converts coercion Symbols.Constant.toPrimitive.id (start (.primitive (.big n)))
      (some .number) (.object holder)
      (.normal (.primitive (.big n)),{(start (.primitive (.big n))) with
        extra:=⟨.primitive (.big (n+1)),1⟩}) := old_once rfl

set_option exponentiation.threshold 4096 in
theorem one_once :
    Conversion.Exotic.Converts coercion Symbols.Constant.toPrimitive.id (start (num 1))
      (some .number) (.object holder)
      (.normal (num 1),{(start (num 1)) with extra:=⟨num 2,1⟩}) := old_once (x:=.number (.ofNat 1)) (y:=num 2) (by kernel_rfl)
end JsProof.Test262.TypedRangeReturn
