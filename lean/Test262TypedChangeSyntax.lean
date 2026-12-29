import Test262TypedWith
import ObjectTypedSorted
import Test262Sort

/-!
Direct and helper-backed typed arrays. The only non-default comparator
is an unmodified local closure whose body is b - a on bounded integers.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedChange
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArrayIndex (Snapshot)
open ByteConversions (Column atIndex)
open DataViews (Bytes History Encoding Update Admits replay)
open KeyedTable.Read (take word text datum Reader)
open Assignments (ascii)
open TypedCallback (Parts)
open TypedCallback.Read (binding same raises finish)
open TypedArrays.Replacement (Plan Checked plan)
open TypedColumn (normalize Writes Normalized)
open TypedArrayStates (Layout target targetId bufferId callbackId)
open TypedWith (Image fetches Copied)
open TypedSameType (Independent Stored)
open TypedSpeciesDefault (fresh)
open TypedArrayBrands (Entry resolve enter)
open TypedSpan (Every every)
open TypedCtorNew (Source Made)
open TypedArrays.Order (InOrder)

abbrev Tokens := Lex.Tokens
def lexAll := TypedCallback.lexAll

inductive Action where
  | reverse
  | sort (descending : Bool)
  | replace (offset value : Datum)
  deriving Repr, Lean.ToExpr, DecidableEq

def Action.name : Action → String
  | .reverse => "toReversed"
  | .sort _ => "toSorted"
  | .replace .. => "with"

def Action.entry : Action → Entry
  | .reverse => ⟨29,.prototype,"toReversed",0,.validate⟩
  | .sort _ => ⟨30,.prototype,"toSorted",1,.comparator⟩
  | .replace .. => TypedWith.method

def Action.args : Action → List V
  | .sort true => [.object callbackId]
  | .replace i v => [.primitive i,.primitive v]
  | _ => []

theorem Action.installed (a : Action) : resolve .prototype a.name = some a.entry := by
  cases a <;> rfl

def actionKey (descending : Bool) : ArraySort.Keyer :=
  if descending then SortScripts.numericKey true else TypedArrays.Order.key false

def Difference (descending : Bool) :=
  descending = true → ∀ x y m n,
  actionKey descending x = some (.numeric m) →
  actionKey descending y = some (.numeric n) →
  ∃ (v w : Values.Number) (i j : Int), x = .primitive (.number v) ∧ y = .primitive (.number w) ∧
    v.strictEqual (.ofInt i) = true ∧ w.strictEqual (.ofInt j) = true ∧
    (j-i).natAbs ≤ 2^53 ∧ ArraySort.le (.numeric m) (.numeric n) =
      (Values.Number.ofInt (j-i)).le (Values.Number.ofInt 0)

theorem difference (descending : Bool) : Difference descending := by
  intro yes x y m n left right
  subst descending
  exact SortScripts.numeric_order (desc:=true) left right

def reverseCells (xs : Column) : Nat → Column
  | 0 => []
  | n+1 => TypedWith.item xs n :: reverseCells xs n

def replacePlan (xs : Column) (i x : Datum) :=
  plan (TypedWith.machine .plain (some xs.length)) TypedWith.start (.primitive i) (.primitive x)

def apply (xs : Column) : Action → Option Column
  | .reverse => some (reverseCells xs xs.length)
  | .sort desc => TypedArrays.Order.order (actionKey desc) xs
  | .replace i x => do
    let (.normal (.copy n k v),h) ← replacePlan xs i x | none
    guard (n = xs.length ∧ h = TypedWith.start)
    return TypedWith.input xs k v 0 n

inductive Origin where
  | literal (via : Bool) (cells : Column)
  | countZero
  deriving Repr, Lean.ToExpr, DecidableEq

def Origin.source : Origin → Source
  | .literal via xs => .list via xs
  | .countZero => .count 0

def Origin.cells : Origin → Column
  | .literal _ xs => xs
  | .countZero => []

theorem Origin.actual (o : Origin) (e : Element) : o.source.cells e = o.cells := by
  cases o <;> rfl

structure Row where
  origin : Origin
  op : Action
  expected : Column
  deriving Repr, Lean.ToExpr

def Row.accept (row : Row) (e : Element) :=
  row.origin.source.valid e && decide (normalize e row.expected = some row.expected)

def Row.valid (row : Row) :=
  decide (row.origin.cells.length ≤ 10 ∧ apply row.origin.cells row.op = some row.expected) &&
  (Family.numeric.elements true).all row.accept

namespace Read

def array := TypedWith.Read.array
def compare := TypedWith.Read.compare
def op (descending : Bool) (t : Tokens) : Option (Action × Tokens) := do
  let t ← take [.dot] t
  if descending then
    return (.sort true,← take [.word "toSorted",.lp,.word "reverseNumericCompare",.rp] t)
  if let some t := take [.word "toSorted",.lp,.rp] t then return (.sort false,t)
  if let some t := take [.word "toReversed",.lp,.rp] t then return (.reverse,t)
  let (i,t) ← datum (← take [.word "with",.lp] t)
  let (v,t) ← datum (← take [.comma] t)
  return (.replace i v,← take [.rp] t)

end Read
end JsProof.Test262.TypedChange
