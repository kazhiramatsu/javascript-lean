import ObjectIntlConstruction
import ObjectStringConversion
import ObjectDateTimeClip

/-!
ECMA-402 (2026) §§11.3.4–5, 11.5.9, 16.3.4–5, 16.5.16, 16.5.19,
17.3.4 and 17.5.4. This phase ends before consulting locale-specific
data. Mathematical conversion handles Symbol, NaN and small integral
Numbers, reading the actual decimal rendering. BigInt and direct string
inputs to ToIntlMathematicalValue have no rule in this fragment.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Endpoints
open Values (Text Number)
inductive Method where
  | date | dateParts | number | numberParts | plural
  deriving Repr, Lean.ToExpr, DecidableEq

def Method.service : Method → Service
  | .date | .dateParts => .dateTime
  | .number | .numberParts => .number
  | .plural => .plural

def Method.name : Method → String
  | .date | .number => "formatRange"
  | .dateParts | .numberParts => "formatRangeToParts"
  | .plural => "selectRange"

inductive Measure where
  | instant (n : Number)
  | integer (z : Int)
  | negativeZero | nan
  deriving Repr, Lean.ToExpr, DecidableEq

def Measure.bad : Measure → Bool
  | .instant n => decide (Dates.TimeClip.run n = .invalid)
  | .nan => true
  | .negativeZero | .integer _ => false

/-- A nonempty string of decimal digits, interpreted in mathematical
    integers. This fragment only receives Number::toString outputs. -/
def digits : Nat → Text → Option Nat
  | n,[] => some n
  | n,d::ds => if 48 ≤ d ∧ d ≤ 57 then digits (10*n+(d-48)) ds else none

def unsigned : Text → Option Nat
  | [] => none
  | d::ds => digits 0 (d::ds)

def integer : Text → Option Int
  | 45::ds => (unsigned ds).map (fun n => -Int.ofNat n)
  | ds => (unsigned ds).map Int.ofNat

def magnitude (codec : Strings.Codec) (n : Number) : Option Measure := do
  if n = .negZero then return .negativeZero
  let t ← codec.number n
  if t = [78,97,78] then
    guard (n = .nan)
    return .nan
  let i ← integer t
  guard (i.natAbs ≤ 9007199254740991 ∧ Number.ofInt i = n)
  return .integer i

def numeric (c : Strings.Codec) : Value → Option (Completion Measure)
  | .primitive (.number n) => (magnitude c n).map Completion.normal
  | .symbol _ => some .typeError
  | _ => none

def primitive (m : Method) (codec : Strings.Codec) (x : Value) : Option (Completion Measure) :=
  if m.service = .dateTime then
    (codec.asNumber x).map (Completion.map Measure.instant)
  else numeric codec x

variable {S : Type}

def convert (m : Method) (ops : Strings.Ops S) (h : Heap S) (v : Value) :=
  Strings.coerce ops h v .number (primitive m ops.codec)

abbrev Converted (m : Method) (ops : Strings.Ops S) (h : Heap S) (v : Value) :=
  Strings.Coerced ops h v .number (primitive m ops.codec)

structure Pair where
  left : Measure
  right : Measure
  deriving DecidableEq, Repr, Lean.ToExpr

def raise (p : ObjectId) (h : Heap S) : Outcome S Pair :=
  (.throwValue (.object h.nodes.length),(h.allocate {prototype:=some p}).2)

def finish (p : ObjectId) (x y : Measure) (h : Heap S) : Outcome S Pair :=
  if x.bad then raise p h else if y.bad then raise p h else (.normal ⟨x,y⟩,h)

def missing (left right : Value) := decide (left = Value.undef ∨ right = Value.undef)

def normalize (m : Method) (ops : Strings.Ops S) (p : ObjectId) (h : Heap S)
    (left right : Value) : Option (Outcome S Pair) :=
  if missing left right then some (.typeError,h)
  else Outcome.after (convert m ops h left) fun x t =>
    Outcome.after (convert m ops t right) fun y u => some (finish p x y u)

def pair : List Value → Value × Value
  | [] => (.undef,.undef)
  | [v] => (v,.undef)
  | x::y::_ => (x,y)

def run (m : Method) (slots : Slots) (ops : Strings.Ops S) (p : ObjectId)
    (h : Heap S) (receiver : Value) (args : List Value) :=
  enter slots m.service.name receiver args h fun _ vs t =>
    normalize m ops p t (pair vs).1 (pair vs).2

theorem before {m : Method} {slots : Slots} {v}
    (unbranded : initialized slots m.service.name v = false)
    (ops : Strings.Ops S) (p : ObjectId) (h : Heap S) (args : List Value) :
    run m slots ops p h v args = some (.typeError,h) :=
  reject unbranded Pair _

theorem undefined_first {x y} (one : x = Value.undef ∨ y = Value.undef)
    (m : Method) (ops : Strings.Ops S) (p : ObjectId) (h : Heap S) :
    normalize m ops p h x y = some (.typeError,h) := by
  rw [normalize,missing,decide_eq_true one]; rfl

theorem first_bad {x : Measure} (bad : x.bad = true) (p : ObjectId) (y : Measure)
    (h : Heap S) : finish p x y h = raise p h := by
  rw [finish,bad]; rfl

theorem other_bad {y : Measure} (bad : y.bad = true) (p : ObjectId) (x : Measure)
    (h : Heap S) : finish p x y h = raise p h := by
  rw [finish,bad]
  cases x.bad <;> rfl

theorem fresh (p : ObjectId) (h : Heap S) :
    h.node h.nodes.length = none ∧
      (raise p h).2.node h.nodes.length = some {prototype:=some p} :=
  ⟨h.allocate_fresh {prototype:=some p},h.node_allocate {prototype:=some p}⟩

end JsProof.Objects.Intl.Endpoints
