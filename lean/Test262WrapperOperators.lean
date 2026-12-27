import Test262WrapperToPrimitive

/-! Pure continuations of one wrapper conversion. The operation,
including its actual hint, comes from syntax. In particular binary +
uses the default hint even when both numeric operands are BigInts.
Unsupported normal cases never produce a claim. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Wrappers
open Objects
open Values (Number Text Datum)

abbrev Table := List (Text × Datum)

inductive Use where
  | concatenate (left : Text)
  | asText
  | asNumber
  | unaryPlus
  | plusBig (rhs : Int)
  | timesBig (rhs : Int)
  | onePlus
  | timesOne
  | minusZero
  | divideZero
  | lessEqualText (rhs : Text)
  | loose (rhs : Objects.Value) (negated : Bool)
  | index (table : Table)
  | date (readTime : Bool)
  deriving Repr, Lean.ToExpr

def Use.hint : Use → Option Conversion.Hint
  | .concatenate _ | .plusBig _ | .onePlus | .loose .. | .date _ => none
  | .index _ | .asText => some .string
  | _ => some .number

inductive Result where
  | value (v : Datum)
  | typeError
  | harness
  | dateText (source : Text)
  deriving Repr, Lean.ToExpr

def stringify : Objects.Value → Option Text
  | .primitive .undef => some (Assignments.ascii "undefined")
  | .primitive .null => some (Assignments.ascii "null")
  | .primitive (.big z) => some (BigIntRadix.render 10 z)
  | .primitive d => BigIntWidth.joined (some d)
  | _ => none

def number : Datum → Option Number
  | .number n => some n
  | .text s => NumericText.toNumber s
  | .flag b => some (Number.ofNat (if b then 1 else 0))
  | .null => some (Number.ofNat 0)
  | .undef => some .nan
  | .big _ => none

def divideByZero : Number → Number
  | .nan => .nan
  | .signed neg magnitude =>
    if magnitude.val = 0 then .nan else if neg then .negInfinity else .posInfinity

def numeric (f : Number → Number) : Objects.Value → Option Result
  | .symbol _ | .primitive (.big _) => some .typeError
  | .primitive d => do return .value (.number (f (← number d)))
  | _ => none

def loose : Objects.Value → Objects.Value → Option Bool
  | .symbol i,.symbol j => some (decide (i = j))
  | .symbol _,.primitive _ | .primitive _,.symbol _ => some false
  | .primitive (.text a),.primitive (.text b) => some (decide (a = b))
  | .primitive (.big a),.primitive (.big b) => some (decide (a = b))
  | .primitive (.number a),.primitive (.number b) => some (a.strictEqual b)
  | .primitive (.text a),.primitive (.number b) => do return (← NumericText.toNumber a).strictEqual b
  | .primitive (.number a),.primitive (.text b) => do return a.strictEqual (← NumericText.toNumber b)
  | _,_ => none

def tableObject (xs : Table) : Objects.Object :=
  {properties := xs.map fun item => (.string item.1,.fresh (.primitive item.2))}

def tableHeap (xs : Table) : Heap Unit := ⟨[tableObject xs],()⟩

-- Only successful own data property reads are supported. The source
-- grammar excludes duplicate keys and the __proto__ setter spelling.
def lookup (xs : Table) (key : Text) : Option Result :=
  match (tableObject xs).own (.string key) with
  | some (.data (.primitive v) ..) => some (.value v)
  | _ => none

theorem lookup_read (hit : lookup xs key = some r) :
    ∃ v, r = .value v ∧ ∀ call, Get call (tableHeap xs) 0 (.string key) (.object 0) 1
      (.normal (.primitive v),tableHeap xs) := by
  rw [lookup] at hit
  split at hit
  next own => cases hit;exact ⟨_,rfl,fun _ => ⟨_,.own (o:=tableObject xs) rfl own,.data⟩⟩
  next => cases hit

def post (x : Objects.Value) : Use → Option Result
  | .loose rhs neg => do return .value (.flag ((← loose x rhs) != neg))
  | .index xs => do lookup xs (← stringify x)
  | .concatenate before => match x with
    | .symbol _ => some .typeError
    | _ => do return .value (.text (before ++ (← stringify x)))
  | .asText => match x with
    | .symbol _ => some .typeError
    | _ => do return .value (.text (← stringify x))
  | .asNumber => match x with
    | .primitive (.big z) => some (.value (.number (Number.ofInt z)))
    | _ => numeric id x
  | .unaryPlus | .timesOne | .minusZero => numeric id x
  | .divideZero => numeric divideByZero x
  | .plusBig rhs => match x with
    | .primitive (.big z) => some (.value (.big (z+rhs)))
    | .primitive (.text t) => some (.value (.text (t ++ BigIntRadix.render 10 rhs)))
    | .primitive _ | .symbol _ => some .typeError
    | _ => none
  | .timesBig rhs => match x with
    | .primitive (.big z) => some (.value (.big (z*rhs)))
    | .primitive _ | .symbol _ => some .typeError
    | _ => none
  | .onePlus => match x with
    | .primitive (.big _) | .symbol _ => some .typeError
    | .primitive (.text t) => some (.value (.text (49 :: t)))
    | _ => none
  | .lessEqualText _ => match x with
    | .symbol _ => some .typeError
    | _ => none
  | .date readTime => match x with
    | .primitive (.big _) | .symbol _ => some .typeError
    | .primitive (.text t) => if readTime then some (.dateText t) else none
    | _ => none

def finish (use : Use) : Answer → Option Result
  | .typeError => some .typeError
  | .throwValue (.object i) => if i = failureId then some .harness else none
  | .throwValue _ => none
  | .normal v => post v use

theorem abrupt (use : Use) :
    finish use .typeError = some .typeError ∧
    finish use (.throwValue (.object failureId)) = some .harness := ⟨rfl,rfl⟩

theorem bigint_plus (z : Int) :
    post (.primitive (.big z)) .unaryPlus = some .typeError ∧
    post (.primitive (.big z)) .asNumber = some (.value (.number (Number.ofInt z))) ∧
    post (.primitive (.big z)) .onePlus = some .typeError := ⟨rfl,rfl,rfl⟩

end JsProof.Test262.Wrappers
