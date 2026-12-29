import Test262TypedImmutableDataViewStore
import ObjectArrayWrite
import ObjectStringConversion
import Test262DataViewTable
import Test262NumericText
import Test262SymbolIdentity
import Test262BigIntConversionCast

/-!
The two concise valueOf methods close over the current calls binding. Its heap identity changes when the binding is reset. Push checks the existing writable length, the exotic indexed write and its new length. Missing operations remain unsupported.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TypedImmutableDataView
open JsProof.Values JsProof.Objects
open JsProof.Objects.DataViews (Operation Slot Slots Format Access Conversions Prepares)

open Assign (indexKey lengthKey)

abbrev Memory := Heap ObjectId

def offsetId := 8
def offsetFn := 9
def valueId := 10
def valueFn := 11
def getFn := 12
def setFn := 13
def empty := Arrays.build (some 0) 0 []

def methodKey (f : Format) (write : Bool) := Key.string (Assignments.ascii (DataViewTable.key ⟨write,f⟩))

def prototype (f : Format) :=
  (({} : Object).put (methodKey f false) (.data (.object getFn) true false true)).put
    (methodKey f true) (.data (.object setFn) true false true)

def literal (fn : ObjectId) :=
  ({prototype := some 0} : Object).put Conversion.valueOfKey (.fresh (.object fn))

def view : Object := {prototype := some 6}

/-- The old and new call arrays have distinct identities. Reserve the
control view's fresh addresses. Its internal slot is installed only
when the right-hand subexpression of assert.sameValue is reached. -/
def realm (f : Format) : Memory :=
  ⟨[{}, {}, {}, view, {}, view, prototype f, empty, literal offsetFn, {},
    literal valueFn, {}, {}, {}],7⟩

def reset (h : Memory) : Memory :=
  let (id,t) := h.allocate empty
  {t with extra := id}

theorem reset_fresh (h : Memory) :
    h.node (reset h).extra = none ∧ (reset h).node (reset h).extra = some empty ∧
      ∀ j o, h.node j = some o → (reset h).node j = some o :=
  ⟨h.allocate_fresh empty,h.node_allocate empty,fun _ _ hit => Heap.allocate_preserves hit _⟩

def label (s : String) := Objects.Value.primitive (.text (Assignments.ascii s))

def push (h : Memory) (name : String) : Option Memory := do
  let o ← h.node h.extra
  let (n,true) ← Arrays.lengthOf o | none
  guard (n < Arrays.maxLength)
  let (true,t) := Arrays.writeElement o n true (indexKey n) (label name) | none
  guard (Arrays.lengthOf t = some (n+1,true))
  return h.setNode h.extra t

def offsetLabel := "byteOffset.valueOf"
def valueLabel := "value.valueOf"

def inert : Calls ObjectId := fun _ _ _ h => (.typeError,h)

def dispatch (h : Memory) (fn receiver : Objects.Value) (args : List Objects.Value) :
    Option (Outcome ObjectId Objects.Value) := do
  guard (args = [])
  if fn = .object offsetFn then
    guard (receiver = .object offsetId)
    return (.normal (.primitive (.number .posZero)),← push h offsetLabel)
  guard (fn = .object valueFn ∧ receiver = .object valueId)
  return (.normal (.primitive (.text [49])),← push h valueLabel)

def conversion : Conversion.Operations ObjectId where
  get h i k := Objects.get inert h i k (.object i) 2
  callable _ v := decide (v = .object offsetFn ∨ v = .object valueFn)
  call := dispatch

def ops : Strings.Ops ObjectId where
  codec := ⟨fun _ => none,fun _ => none,NumericText.toNumber⟩
  conversion := conversion
  toPrimitive := Symbols.Constant.toPrimitive.id
  isRegExp _ _ := none

def offset (h : Memory) := Strings.toNumber ops h (.object offsetId)
def stringOne (h : Memory) :=
  Conversion.Exotic.run conversion Symbols.Constant.toPrimitive.id h (some .number) (.object valueId)

def Actual (h t : Memory) :=
  Strings.Coerced ops h (.object offsetId) .number ops.codec.asNumber (.normal .posZero,t)

theorem offset_iff : offset h = some (.normal .posZero,t) ↔ Actual h t := Strings.coerce_iff

theorem zero_index : DataViews.toIndex .posZero = .ok 0 := DataViews.index_natural (n:=0) (by decide)

end JsProof.Test262.TypedImmutableDataView
