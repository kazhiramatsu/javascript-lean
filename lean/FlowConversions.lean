import FlowWorld
import Test262NumberText
import FlowLooseEquality

/-!
Pure conversions. String-to-number and String-to-BigInt share the
Test262 grammars. An invalid integer string makes a mixed BigInt
comparison unordered. A missing conversion result blocks execution.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
namespace JsProof.Flow

def ascii (s : String) : Values.Text := (bytes s).map Char.toNat

def primitiveText : Values.Datum → Option Values.Text
  | .undef => some (ascii "undefined")
  | .null => some (ascii "null")
  | .flag b => some (ascii (if b then "true" else "false"))
  | .text v => some v
  | .big n => some (ascii (toString n))
  | .number n => Test262.NumberText.render n

def propertyKey : Val → Option Key
  | .primitive v => (primitiveText v).map .string
  | .symbol id => some (.symbol id)
  | .object _ => none

theorem staticKey (k : Key) : propertyKey (keyValue k) = some k := by
  cases k <;> rfl

def numericValue : Val → Option Reply
  | .object _ => none
  | .symbol _ => some (.error .typeError)
  | .primitive .undef => some (.ok (number .nan))
  | .primitive .null => some (.ok (number .posZero))
  | .primitive (.flag b) => some (.ok (num (if b then 1 else 0)))
  | .primitive (.big z) => some (.ok (big z))
  | .primitive (.number n) => some (.ok (number n))
  | .primitive (.text s) => (Test262.NumericText.toNumber s).map fun n => .ok (number n)

def primitiveUnary (op : Unary) (v : Val) : Option Reply :=
  match op,v with
  | .pos,.primitive (.text s) =>
    (Test262.NumericText.toNumber s).map fun n => .ok (number n)
  | .complement,.primitive (.text s) =>
    (Test262.NumericText.toNumber s).map fun n => .ok (number (Numeric.complement n))
  | .neg,.primitive (.text s) =>
    (Test262.NumericText.toNumber s).map fun n => .ok (number n.negate)
  | _,_ => unary op v

private def converted : Val → Option Val
  | .primitive (.text s) => (Test262.NumericText.toNumber s).map number
  | v => some v

private def compareInteger (op : Binary) (left : Bool) (x : Int)
    (s : Values.Text) : Option Reply :=
  match Test262.BigIntText.parse s with
  | none => some (.ok (flag false))
  | some y => if left then binary op (big x) (big y) else binary op (big y) (big x)

/-- Strict equality never coerces. Addition converts the other primitive
once when either input is text. Relational operators preserve text pairs. -/
def primitiveBinary (op : Binary) (x y : Val) : Option Reply :=
  match op with
  | .eq | .ne | .andOp | .orOp | .coalesce => binary op x y
  | .loose invert => Loose.result invert x y
  | .add =>
    match x,y with
    | .primitive (.text a),.primitive b => do binary .add (text a) (text (← primitiveText b))
    | .primitive a,.primitive (.text b) => do binary .add (text (← primitiveText a)) (text b)
    | _,_ => binary op x y
  | .lt | .le | .gt | .ge =>
    match x,y with
    | .primitive (.text _),.primitive (.text _) => binary op x y
    | .primitive (.big n),.primitive (.text s) => compareInteger op true n s
    | .primitive (.text s),.primitive (.big n) => compareInteger op false n s
    | _,_ => do binary op (← converted x) (← converted y)
  | .sub | .mul | .div | .rem | .exp
  | .shl | .shr | .ushr | .band | .bxor | .bor => do binary op (← converted x) (← converted y)

def incremented (increment : Bool) (v : Val) : Option Reply :=
  let one := match v with
    | .primitive (.big _) => big 1
    | _ => num 1
  binary (if increment then .add else .sub) v one

theorem numeric_string (s : Values.Text) (n : Values.Number)
    (parsed : Test262.NumericText.toNumber s = some n) :
    numericValue (text s) = some (.ok (number n)) := by
  rw [text,numericValue,parsed]
  rfl

theorem incremented_big (b : Bool) (z : Int) :
    incremented b (big z) = some (.ok (big (if b then z + 1 else z - 1))) := by
  cases b <;> rfl

theorem numeric_symbol (i : Nat) :
    numericValue (.symbol i) = some (.error .typeError) := rfl

end JsProof.Flow
