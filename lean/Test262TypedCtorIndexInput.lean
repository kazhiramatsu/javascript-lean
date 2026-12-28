import Test262TypedCtorIndexRead
import Test262DataViewPrimitiveMethods
import Test262ArrayStep
import ObjectDataViewIndex

/-!
Each literal row stores the argument, expected integer and label in
distinct slots. The two pure hook objects use the existing closed
OrdinaryToPrimitive heap projection. The fallback object must run
inherited valueOf before its own toString. Logs are in reverse order.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedCtorIndex
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArrayStates (Layout target targetId bufferId)
open TypedArrayIndex (Sample Prepared Snapshot)
open ByteConversions (Column atIndex)
open KeyedTable.Read (take word text datum Reader)
open Assignments (ascii)
open TypedCallback (Parts FamilyZero)
open TypedCallback.Read (binding raises simple same finish array nat)
open TypedCtorProto.Read (ending)

open TypedArrays.Region (Fault Constructed)
open DataViews (Error)
open TypedCtorNew (Size)

open DataViewPrimitive (Observation Converted)
open ArrayCallback.Dense (buffer)
open ArrayCallback.Dense.Table (heap row_at atRow)

def Operand.value : Operand → V
  | .literal v => .primitive v
  | .object text => .object (if text then 4 else 3)

def Row.literal (r : Row) : Object :=
  buffer (some 0) [r.input.value,TypedArrayBrands.number r.expected,.primitive (.text r.label)]

def items (xs : List Row) := heap Row.literal xs {} {}
def noCall : Calls Unit := fun _ _ _ h => (.typeError,h)

def Row.Fields (xs : List Row) (i : Nat) (r : Row) : Prop :=
  let h := items xs
  let read := fun k v => Get noCall h (5+i) (Assign.indexKey k) (.object (5+i)) 1 (.normal v,h)
  read 0 r.input.value ∧ read 1 (TypedArrayBrands.number r.expected) ∧
    read 2 (.primitive (.text r.label))

theorem fields {xs : List Row} {i : Nat} {r : Row} (hit : atRow xs i = some r) :
    r.Fields xs i := by
  have seen := row_at hit Row.literal {} {}
  exact ⟨⟨_,.own seen (d:=.fresh r.input.value) rfl,.data⟩,
    ⟨_,.own seen (d:=.fresh (TypedArrayBrands.number r.expected)) rfl,.data⟩,
    ⟨_,.own seen (d:=.fresh (.primitive (.text r.label))) rfl,.data⟩⟩

def Hooks.argument (h : Hooks) (s : Bool) : Nat := if s then h.text else h.value
def Hooks.projection (h : Hooks) (s : Bool) : DataViewPrimitive.Hooks :=
  if s then {toString := some (.method (.number h.text))}
  else {valueOf := some (.method (.number h.value))}

def events (s : Bool) : List Observation :=
  let first := [Observation.get Conversion.valueOfKey,.get (.symbol DataViewPrimitive.symbol)]
  if s then .invoke 4 (.object 0) [] :: .get Conversion.toStringKey ::
    .invoke 5 (.object 0) [] :: first
  else .invoke 3 (.object 0) [] :: first

def Hooks.output (h : Hooks) (s : Bool) : DataViewPrimitive.Reply :=
  (.normal (TypedArrayBrands.number (h.argument s)),
    {DataViewPrimitive.initial (h.projection s) with extra := events s})

theorem Hooks.called (h : Hooks) (s : Bool) :
    Converted (h.projection s) (h.output s) := by
  cases s <;> exact DataViewPrimitive.converted_iff.mp rfl

def Operand.numeric (h : Hooks) : Operand → Option Number
  | .literal d => ArrayScripts.primitiveNumber d
  | .object text => some (.ofNat (h.argument text))

inductive Numeric (h : Hooks) : Operand → Number → Prop where
  | literal : ArrayScripts.primitiveNumber d = some x → Numeric h (.literal d) x
  | object : Converted (h.projection s) (h.output s) →
      Numeric h (.object s) (.ofNat (h.argument s))

theorem numeric_iff {a : Operand} {h : Hooks} {x : Number} :
    a.numeric h = some x ↔ Numeric h a x := by
  constructor
  · intro seen
    cases a with
    | literal => exact .literal seen
    | object s => cases seen;exact .object (h.called s)
  · intro done
    cases done with
    | literal ok => exact ok
    | object => rfl

-- A single object argument selects array-like initialization. An
-- explicit undefined count selects the implicit-count path. Neither
-- case can use the numeric specialization for that argument.
def Path.indices : Path → Operand → Bool
  | .count,.object _ => false
  | .explicit _,.literal .undef => false
  | _,_ => true

def Row.valid (h : Hooks) (path : Path) (r : Row) :=
  path.indices r.input &&
    match r.input.numeric h with
    | some x =>
      match DataViews.toIndex x with
      | .ok n => decide (n = r.expected)
      | _ => false
    | none => false

def ConvertedIndex (h : Hooks) (path : Path) (r : Row) :=
  path.indices r.input = true ∧ ∃ x, Numeric h r.input x ∧ DataViews.toIndex x = .ok r.expected

theorem valid_iff {h : Hooks} {path : Path} {r : Row} :
    r.valid h path = true ↔ ConvertedIndex h path r := by
  rw [Row.valid,Bool.and_eq_true,ConvertedIndex]
  constructor
  · rintro ⟨ok,answer⟩
    cases cv : r.input.numeric h with
    | none => rw [cv] at answer;cases answer
    | some x =>
      rw [cv] at answer
      refine ⟨ok,x,numeric_iff.mp cv,?_⟩
      cases idx : DataViews.toIndex x with
      | ok n =>
        dsimp only at answer
        rw [idx] at answer
        exact congrArg Except.ok (of_decide_eq_true answer)
      | error => dsimp only at answer;rw [idx] at answer;cases answer
  · rintro ⟨ok,x,cv,idx⟩
    rw [numeric_iff.mpr cv]
    dsimp only
    rw [idx]
    exact ⟨ok,decide_eq_true rfl⟩
end JsProof.Test262.TypedCtorIndex
