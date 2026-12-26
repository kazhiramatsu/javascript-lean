import ObjectArrayCreate
import Test262AssignInputs
import Test262Decimal

/-! Source grammar of closed Array scripts. Number arguments, wrappers,
missing elements and ordinary primitives remain distinct until evaluation.
The Array constructor and the Array call use the same pristine intrinsic. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.ArrayScripts
open Objects Values

inductive Constant where
  | whole (negative : Bool) (n : Nat)
  | tenth (negative : Bool) (digit fraction : Nat)
  | nan | infinity (negative : Bool) | greatest | least
  | text (s : Text) | flag (b : Bool) | null | undef
  deriving Repr, Lean.ToExpr

inductive Atom where
  | literal (p : Constant)
  | box (p : Constant)
  | localRef (name : String)
  deriving Repr, Lean.ToExpr

inductive Builtin where
  | array | arrayProto | functionProto | objectString
  deriving Repr, Lean.ToExpr

inductive Base where
  | atom (v : Atom)
  | builtin (b : Builtin)
  | literal (items : List (Option Atom))
  | invoke (construct : Bool) (args : List Atom)
  deriving Repr, Lean.ToExpr

inductive Name where
  | direct (s : Text)
  | computed (boxed : Bool) (v : Constant)
  deriving Repr, Lean.ToExpr

inductive Expr where
  | base (b : Base)
  | read (b : Base) (k : Name)
  | owns (b : Base) (k : Name)
  | tag (b : Base)
  | callTag (b : Base) (k : Name)
  | typeof (b : Base)
  | proto (b : Base)
  | inherits (proto : Builtin) (b : Base)
  | instance (b : Base)
  deriving Repr, Lean.ToExpr

inductive Attempt where
  | construct (b : Base)
  | length (b : Base) (v : Atom)
  deriving Repr, Lean.ToExpr

inductive Statement where
  | bind (declare : Bool) (name : String) (x : Expr)
  | write (b : Base) (k : Name) (x : Expr)
  | same (negate : Bool) (actual expected : Expr)
  | requireEqual (actual expected failure : Expr)
  | throws (op : Attempt)
  | caught (setup : Option Bool) (op : Attempt) (failure : Expr) (expected : Bool)
  deriving Repr, Lean.ToExpr

-- Assignments.lexAll preserves byte offsets and maps = to gt. Confine
-- the fractional spelling to one digit on each side of the decimal point.
private def boundaries : Source.Tokens → Bool
  | [] => true
  | ⟨.decimal a,i,_⟩ :: ⟨.dot,j,_⟩ :: ⟨.decimal b,k,_⟩ :: ts =>
    decide (a < 10 ∧ b < 10 ∧ i+1 = j ∧ j+1 = k) && boundaries ts
  | ⟨.bang,i,_⟩ :: ⟨.gt,j,_⟩ :: ⟨.gt,k,_⟩ :: ts =>
    decide (i+1 = j ∧ j+1 = k) && boundaries ts
  | ⟨.bang,_,_⟩ :: _ => false
  | _ :: ts => boundaries ts

def lexAll (body : String) : Result Source.Tokens := do
  let ts ← Assignments.lexAll body
  if !boundaries ts then reject "syntax" "invalid numeric or comparison token"
  return ts

def tenths (neg : Bool) (a b : Nat) : Number :=
  .fromMagnitude neg (Decimal.rank ((a*10+b)*Decimal.scale) 10)

theorem tenths_rounded (neg : Bool) (a b : Nat) :
    Decimal.Rounded neg (a*10+b) 10 (tenths neg a b) :=
  (Decimal.ofRatio_iff _ _ _ _).mp rfl

def Constant.value : Constant → Datum
  | .whole neg n => .number (if neg then (Number.ofNat n).negate else Number.ofNat n)
  | .tenth neg a b => .number (tenths neg a b)
  | .nan => .number .nan
  | .infinity neg => .number (if neg then .negInfinity else .posInfinity)
  | .greatest => .number Decimal.maxValue
  | .least => .number (.ofBits 1)
  | .text s => .text s
  | .flag b => .flag b
  | .null => .null
  | .undef => .undef

def localName (id : String) : Bool := ["a","s","x","y","z","obj"].contains id

-- The prototype projection contains every inherited name in this set.
-- All unmodeled standard method names and __proto__ are rejected.
def safe (s : Text) : Bool :=
  ["length","myproperty","getClass","toString","NaN","Infinity","-Infinity","true","false",
    "null","undefined"].any (fun name => decide (s = Assignments.ascii name)) ||
  (!s.isEmpty && s.all (fun u => u == 45 || u == 46 || decide (48 ≤ u ∧ u ≤ 57)))

private def digits (n : Nat) := (Nat.toDigits 10 n).map Char.toNat

private def signedName (neg nonzero : Bool) (s : Text) :=
  if neg && nonzero then Key.string (45 :: s) else .string s

-- Number property names here are exact safe integers, or the short
-- one-decimal spellings with a single digit before the point. The shortest
-- spelling of -0 is "0". Wrappers use their pristine conversion methods.
def Constant.key : Constant → Option Key
  | .whole neg n => some (signedName neg (n != 0) (digits n))
  | .tenth neg a 0 => some (signedName neg (a != 0) (digits a))
  | .tenth neg a b => some (signedName neg true [48+a,46,48+b])
  | .nan => some (.string (Assignments.ascii "NaN"))
  | .infinity neg => some (.string (Assignments.ascii (if neg then "-Infinity" else "Infinity")))
  | .greatest | .least => none
  | .flag b => some (.string (Assignments.ascii (if b then "true" else "false")))
  | .null => some (.string (Assignments.ascii "null"))
  | .undef => some (.string (Assignments.ascii "undefined"))
  | .text units => if safe units then some (.string units) else none

def Name.key : Name → Option Key
  | .direct s => if safe s then some (.string s) else none
  | .computed _ v => v.key

theorem signed_zero_key (neg : Bool) :
    (Constant.whole neg 0).key = some (Assign.indexKey 0) := by cases neg <;> rfl

theorem index_key {n : Nat} (small : n < Arrays.maxLength) :
    ((Constant.whole false n).key.bind Key.arrayIndex) = some n := Arrays.indexKey_parses small

theorem wrapper_key (p : Constant) :
    (Name.computed true p).key = (Name.computed false p).key := rfl

end JsProof.Test262.ArrayScripts
