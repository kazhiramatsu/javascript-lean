import Test262ComputedDecimalName
import ObjectAccess

/-!
ES2025 §6.1.6.1.3. Numeric keys are parametric. All data and behavioral results, including setter assignment expressions, are checked separately by exact Number SameValue.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ComputedPower
open Values (Number Datum Text)
open Objects (Key Object Descriptor Found Heap Outcome)
open Classes.DecimalKeys (Fixed splitBind)

/-- The only key expressions admitted. The checked program has exactly one
expression shared by every key site. All operands are Number literals. -/
inductive Expr where
  | square | mixed
  deriving Repr, DecidableEq, Lean.ToExpr

/-- Quantify over even more operations than the standard permits.
No approximation or concrete result is assumed for exponentiation. -/
structure Policy where
  power : Number → Number → Number
  add : Number → Number → Number
  subtract : Number → Number → Number
  multiply : Number → Number → Number
  divide : Number → Number → Number
  format : Number → Text

def Expr.value (ops : Policy) : Expr → Number
  | .square => ops.power (.ofNat 2) (.ofNat 2)
  | .mixed =>
    let left := ops.add (.ofNat 1) (.ofNat 2)
    let top := ops.multiply (.ofNat 3) (.ofNat 4)
    let bot := ops.power (.ofNat 5) (.ofNat 6)
    ops.subtract left (ops.divide top bot)

def Expr.key (e : Expr) (ops : Policy) := Key.string (ops.format (e.value ops))

def Expr.reference (e : Expr) (ops : Policy) (explicit : Bool) :=
  let n := e.value ops
  if explicit then Key.string (ops.format n) else e.key ops

theorem reference_key (e : Expr) (ops : Policy) (explicit : Bool) :
    e.reference ops explicit = e.key ops := by cases explicit <;> rfl

/-- Number spellings start with an ASCII digit, a minus sign, N or I.
No numeric spelling can collide with an omitted intrinsic property. -/
def numericStart : Text → Bool
  | [] => false
  | c :: _ => decide (48 ≤ c ∧ c ≤ 57) || c == 45 || c == 78 || c == 73

private def ordinaryName (s : String) := (bytes s).map Char.toNat

private theorem miss {s : Text} {names : List String}
    (first : numericStart s = true)
    (excluded : names.all (fun name => !(numericStart (ordinaryName name))) = true) :
    names.any (fun n => decide (s = ordinaryName n)) = false := by
  induction names with
  | nil => rfl
  | cons name tail ih =>
    rw [List.all_cons,Bool.and_eq_true] at excluded
    have ne : s ≠ ordinaryName name := by
      intro eq
      rw [eq] at first
      have no := excluded.1
      rw [first] at no
      cases no
    rw [List.any_cons,decide_eq_false ne,ih excluded.2]
    rfl

theorem numeric_safe {s} (start : numericStart s = true) :
    Classes.WithComputed.safeKey s = true := by
  have h := miss (names := Classes.WithComputed.reservedKeys) start rfl
  exact congrArg Bool.not h

inductive Member where
  | field (value : Number)
  | arrow (result : Number)
  | method (result : Number)
  | pair (getter setter : Number)
  deriving Repr, DecidableEq, Lean.ToExpr

/-- The object-literal grammar requires a single plain field. Classes have
one instance member and one static member (each can be an accessor pair). -/
structure Layout where
  instanceMember : Member
  staticMember : Option Member
  deriving Repr, DecidableEq, Lean.ToExpr

def Layout.member (p : Layout) (isStatic : Bool) :=
  if isStatic then p.staticMember else some p.instanceMember

inductive Operation where
  | read | call | write (rhs : Number)
  deriving Repr, DecidableEq, Lean.ToExpr

structure Assertion where
  isStatic : Bool
  explicit : Bool
  operation : Operation
  expected : Number
  deriving Repr, DecidableEq, Lean.ToExpr

structure Program where
  expression : Expr
  layout : Layout
  statements : List Assertion
  deriving Repr, DecidableEq, Lean.ToExpr

/-- The result comes from a field, a function body, or the RHS of the
assignment. The expression supplying the key never supplies these values. -/
def Member.result : Member → Operation → Option Number
  | .field n,.read | .pair n _,.read => some n
  | .pair ..,.write v => some v
  | .arrow n,.call | .method n,.call => some n
  | _,_ => none

def Layout.result (p : Layout) (a : Assertion) : Option Number := do
  let m ← p.member a.isStatic
  m.result a.operation

def verify (p : Layout) (a : Assertion) := decide (p.result a = some a.expected)

def check (p : Program) := p.statements.all (verify p.layout)

end JsProof.Test262.ComputedPower
