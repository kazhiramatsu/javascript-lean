import JData
import JArithmetic
namespace JsProof.JSCert.Concrete
open Values Test262.Decimal
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 4096

def truncated (x : Number) : Int :=
  match x.finiteUnits with
  | some (neg,n) => if neg then -Int.ofNat (n / scale) else Int.ofNat (n / scale)
  | none => 0

def signed32 (z : Int) := (z + 2147483648) % 4294967296 - 2147483648
def decimalParts (s : String) : Option Number := do
  let neg := s.startsWith "-"
  let u := if neg || s.startsWith "+" then (s.drop 1).toString else s
  if u == "Infinity" then return if neg then .negInfinity else .posInfinity
  let chunks := u.toLower.splitOn "e"
  guard (chunks.length ≤ 2)
  let e := chunks[1]?.getD "0"
  let exp ← (if e.startsWith "+" then (e.drop 1).toString else e).toInt?
  let ds := (chunks.headD "").splitOn "."
  guard (ds.length ≤ 2)
  let frac := ds[1]?.getD ""
  let n ← ((ds.headD "") ++ frac).toNat?
  let power := exp - frac.length
  if n == 0 || power < -(Int.ofNat (toString n).length) - 325 then
    return if neg then .negZero else .posZero
  if power > 309 then return if neg then .negInfinity else .posInfinity
  let (a,b) := parts n power
  ofRatio neg a b

/-- The earlier reader, retained to state exactly what the lexical guard
changes. Callers converting JavaScript strings use `fromText` below. -/
def fromTextUnchecked (s : List Nat) : Number := Id.run do
  let ws := fun (n : Nat) => [9,10,11,12,13,32,160,5760,6158,8232,8233,8239,8287,12288,65279].contains n || (8192 ≤ n && n ≤ 8202)
  let trimmed := ((s.dropWhile ws).reverse.dropWhile ws).reverse
  if trimmed.isEmpty then return .posZero
  if trimmed.any (· > 127) then return .nan
  let str := String.ofList (trimmed.map Char.ofNat)
  if str.toLower.startsWith "0x" && str.length > 2 then
    let mut v := 0
    for c in (str.toLower.drop 2).toString.toList do
      if c.isDigit then v := v*16 + (c.toNat-48)
      else if 'a' ≤ c && c ≤ 'f' then v := v*16 + (c.toNat-87)
      else return .nan
    return Number.ofNat v
  return (decimalParts str).getD .nan

/-- Lean's integer readers accept digit separators. Removing a leading
plus from an exponent can also expose a second sign to `toInt?`. Neither
an underscore nor adjacent + and - can occur in a StringNumericLiteral. -/
def malformedNumberText (s : List Nat) : Bool :=
  s.contains 95 || (s.zip s.tail).contains (43,45)

def fromText (s : List Nat) : Number :=
  if malformedNumberText s then .nan else fromTextUnchecked s

def zeros (n : Nat) := String.ofList (List.replicate n '0')
def formatDigits (m : Nat) (power : Int) : String := Id.run do
  let ds := toString m
  let p := power + ds.length
  if p > 21 || p ≤ -6 then
    return (ds.take 1).toString ++ (if ds.length > 1 then "." ++ (ds.drop 1).toString else "") ++
      "e" ++ (if p > 0 then "+" else "") ++ toString (p-1)
  if p ≤ 0 then return "0." ++ zeros p.natAbs ++ ds
  if power ≥ 0 then return ds ++ zeros power.toNat
  return (ds.take p.toNat).toString ++ "." ++ (ds.drop p.toNat).toString

def numberString (n : Number) : String := Id.run do
  if n.isNaN then return "NaN"
  if n.isZero then return "0"
  let sign := if Binary64.negative n.bits then "-" else ""
  let some (neg,u) := n.finiteUnits | return sign ++ "Infinity"
  let e := (Int.ofNat (toString u).length) - (toString scale).length
  for i in [:19] do
    let p := e - i
    let (a,b) := parts 1 p
    let q := u*b / (scale*a)
    let r := Binary64.roundEven (u*b) (scale*a)
    for m in [r,q,q+1] do
      if ofRatio neg (m*a) b == some n then return sign ++ formatDigits m p
  return sign ++ formatDigits (u*5^1074) (-1074)

def toNum : Values.Datum → Number
  | .text s => fromText s
  | .number n => n
  | .flag b => Number.ofNat b.toNat
  | .null => .posZero
  | _ => .nan

def toStr : Values.Datum → T
  | .text s => units s
  | .number n => text (numberString n)
  | .flag b => text (toString b)
  | .null => text "null"
  | .undef => text "undefined"
  | .big i => text (toString i)

def strictEq (x y : T) :=
  match x,y with
  | .val (.primitive (.number a)), .val (.primitive (.number b)) => a.strictEqual b
  | _,_ => x == y

/-- JSCert elementary arithmetic, shared with the Test262 kernel.
    JsPrettyRules.red_expr_puremath_op_1 and pre/post increment use
    these five names through apply. The former implementation used
    Float.ofBits for four names and a separate remainder computation.
    All branches below obtain a binary64 Number by total evaluation,
    including the exceptional operands NaN, infinities and signed zero.
    Unsupported names remain internal faults. -/
def math (k : String) (x y : Number) : T :=
  match k with
  | "JsNumber.add" => num (ExactArithmetic.evaluate .add x y)
  | "sub" => num (ExactArithmetic.evaluate .sub x y)
  | "mult" => num (ExactArithmetic.evaluate .mul x y)
  | "div" => num (ExactArithmetic.evaluate .div x y)
  | "mod" => num (ExactArithmetic.evaluate .mod x y)
  | _ => .fault k

def bitsOp (k : String) (x y : Int) : T :=
  let a := (x%4294967296).toNat.toUInt32
  let b := (y%4294967296).toNat.toUInt32
  let s := fun (v : UInt32) => T.z (signed32 v.toNat)
  match k with
  | "bitwise_and" => s (a &&& b)
  | "bitwise_or" => s (a ||| b)
  | "bitwise_xor" => s (a ^^^ b)
  | "left_shift" => s (a <<< b)
  | "right_shift" => .z (signed32 x / (2^(y%32).toNat))
  | "unsigned_right_shift" => .z ((a >>> b).toNat)
  | _ => .fault k

def numeric : String → List T → Option T
  | "0", [] => some (.z 0)
  | "1", [] => some (.z 1)
  | "4294967295", [] => some (.z 4294967295)
  | "+", [.z a,.z b] => some (.z (a+b))
  | "-", [.z a,.z b] => some (.z (a-b))
  | "<", [.z a,.z b] => some (flag (a<b))
  | ">", [.z a,.z b] => some (flag (a>b))
  | "<=", [.z a,.z b] => some (flag (a≤b))
  | ">=", [.z a,.z b] => some (flag (a≥b))
  | "abs", [.z a] => some (.z a.natAbs)
  | "JsNumber.of_int", [.z i] => some (num (.ofInt i))
  | "JsNumber.modulo_32", [.z i] => some (.z (i%32))
  | "JsNumber.int32_bitwise_not", [.z i] => some (.z (signed32 (-i-1)))
  | "JsNumber.to_int32", [.val (.primitive (.number n))] => some (.z (signed32 (truncated n)))
  | "JsNumber.to_uint32", [.val (.primitive (.number n))] => some (.z (truncated n % 4294967296))
  | "JsNumber.zero", [] => some (num .posZero)
  | "JsNumber.infinity", [] => some (num .posInfinity)
  | "JsNumber.neg_infinity", [] => some (num .negInfinity)
  | "JsNumber.nan", [] => some (num .nan)
  | "JsNumber.neg", [.val (.primitive (.number n))] => some (num n.negate)
  | "convert_number_to_integer", [.val (.primitive (.number n))] =>
    some (num (if n.isNaN then .posZero else if !n.isFinite then n else
      let i := truncated n
      if i == 0 && Binary64.negative n.bits then .negZero else .ofInt i))
  | "convert_prim_to_string", [.z i] => some (text (numberString (.ofInt i)))
  | "convert_prim_to_number", [.val (.primitive d)] => some (num (toNum d))
  | "JsNumber.to_string", [.val (.primitive d)]
  | "convert_bool_to_string", [.val (.primitive d)]
  | "convert_prim_to_string", [.val (.primitive d)] => some (toStr d)
  | "convert_value_to_boolean", [.val (.primitive d)] => some (flag d.truth)
  | "convert_value_to_boolean", [.val (.object _)] => some yes
  | "strict_equality_test", [x,y] | "equality_test_for_same_type", [_,x,y] => some (flag (strictEq x y))
  | "inequality_test_primitive", [.val (.primitive (.text a)),.val (.primitive (.text b))] => some (flag (decide (a < b)))
  | "inequality_test_primitive", [.val (.primitive a),.val (.primitive b)] =>
    some ((((toNum a).lessThan (toNum b)).map flag).getD undef)
  | "type_of", [x] => some (atom ("type_" ++ x.ty))
  | "String.length", [.val (.primitive (.text s))] => some (.z s.length)
  | "string_sub", [.val (.primitive (.text s)),.z i,.z n] => some (units ((s.drop i.toNat).take n.toNat))
  | "++", [.val (.primitive (.text a)),.val (.primitive (.text b))]
  | "String.append", [.val (.primitive (.text a)),.val (.primitive (.text b))]
  | "string_concat", [.val (.primitive (.text a)),.val (.primitive (.text b))] => some (units (a++b))
  | _,_ => none
end JsProof.JSCert.Concrete
