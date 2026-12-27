import ObjectKeyedGate
import ObjectArraySearchWindow

/-!
The shared front of all seven Set composition methods in ECMA-262
(2025) §24.2.4. RequireInternalSlot on the receiver precedes GetSetRecord
on the argument. Each operation here carries its actual resulting heap.
Unavailable host operations produce no result.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Objects.Keyed
open Values

inductive Op where
  | difference | intersection | union | symmetricDifference
  | subset | superset | disjoint
  deriving Repr, DecidableEq, Lean.ToExpr

def Op.method : Op → Method
  | .difference => .difference
  | .intersection => .intersection
  | .union => .union
  | .symmetricDifference => .symmetricDifference
  | .subset => .isSubsetOf
  | .superset => .isSupersetOf
  | .disjoint => .isDisjointFrom

def Op.all : List Op :=
  [.difference,.intersection,.union,.symmetricDifference,.subset,.superset,.disjoint]

def Op.parse (name : String) := Op.all.find? fun op => decide (op.method.label = name)

theorem ops_supported (op : Op) :
    Method.supported .set op.method = true ∧ Op.parse op.method.label = some op := by
  cases op <;> decide

inductive Size where
  | finite (n : Nat)
  | infinite
  deriving Repr, DecidableEq, Lean.ToExpr

def Size.atLeast (n : Nat) : Size → Bool
  | .finite k => decide (n ≤ k)
  | .infinite => true

def Size.above (n : Nat) : Size → Bool
  | .finite k => decide (n < k)
  | .infinite => true

structure Record where
  collection : ObjectId
  size : Size
  has : ObjectId
  keys : ObjectId
  deriving Repr, DecidableEq, Lean.ToExpr

structure RecordOps (S : Type) where
  read : Heap S → ObjectId → Key → Option (Outcome S Value)
  number : Heap S → Value → Option (Outcome S Number)
  callable : Heap S → ObjectId → Bool
  range : Heap S → Value × Heap S

def sizeKey := Key.string [115,105,122,101]
def hasKey := Key.string [104,97,115]
def keysKey := Key.string [107,101,121,115]

variable {S : Type}

def readMethod (ops : RecordOps S) (h : Heap S) (i : ObjectId) (k : Key) :
    Option (Outcome S ObjectId) := do
  let result ← ops.read h i k
  result.bind fun v t =>
    match v with
    | .object id => if ops.callable t id then some (.normal id,t) else some (.typeError,t)
    | _ => some (.typeError,t)

def sizeValue (ops : RecordOps S) (h : Heap S) (n : Number) : Outcome S Size :=
  if n = .nan then (.typeError,h)
  else
    match ArraySearch.truncate n with
    | .natural count => (.normal (.finite count),h)
    | .posInfinity => (.normal .infinite,h)
    | _ =>
      let (e,t) := ops.range h
      (.throwValue e,t)

def readSize (ops : RecordOps S) (h : Heap S) (i : ObjectId) : Option (Outcome S Size) := do
  let result ← ops.read h i sizeKey
  result.bind fun raw t => do
    let numeric ← ops.number t raw
    numeric.bind fun num u => some (sizeValue ops u num)

def methods (ops : RecordOps S) (h : Heap S) (i : ObjectId) (count : Size) :
    Option (Outcome S Record) := do
  let first ← readMethod ops h i hasKey
  first.bind fun has t => do
    let second ← readMethod ops t i keysKey
    second.bind fun keys u => some (.normal ⟨i,count,has,keys⟩,u)

def record (ops : RecordOps S) (h : Heap S) : Value → Option (Outcome S Record)
  | .object i => do
    let count ← readSize ops h i
    count.bind fun n t => methods ops t i n
  | _ => some (.typeError,h)

def prepare (ops : RecordOps S) (slots : Slots) (h : Heap S) (receiver other : Value) :
    Option (Outcome S Record) :=
  enter slots .set receiver h (fun _ => record ops h other)

theorem unsupported_receiver {slots : Slots} {v : Value} (bad : slot slots v ≠ some .set)
    (ops : RecordOps S) (h : Heap S) (other : Value) :
    prepare ops slots h v other = some (.typeError,h) := before_body bad

theorem receiver_ok {slots : Slots} {i : ObjectId} (slot : slots i = some .set)
    (ops : RecordOps S) (h : Heap S) (other : Value) :
    prepare ops slots h (.object i) other = record ops h other := accepted slot

theorem non_object {v : Value} (bad : ∀ i, v ≠ .object i)
    (ops : RecordOps S) (h : Heap S) : record ops h v = some (.typeError,h) := by
  cases v with
  | object i => exact False.elim (bad i rfl)
  | _ => rfl

end JsProof.Objects.Keyed
