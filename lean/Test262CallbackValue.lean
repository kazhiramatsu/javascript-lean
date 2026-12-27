import Test262CallbackRead
import Test262NumberText

/-! Callback operands and elementary comparisons. Missing actual arguments
bind a formal to undefined. An inner parameter always shadows a Script
binding of the same name. Observing this requires an explicit object, so
both Script modes agree on the receiver. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.CallbackScripts
open Objects Values ArrayCallback

abbrev V := Objects.Value
abbrev Realm := SearchEffects.Realm
abbrev State := SearchEffects.State

structure Frame where
  params : List String
  call : Invocation

def parameter (name : String) : List String → List V → Option V
  | [], _ => none
  | id :: ids, args =>
    if name = id then some (args.head?.getD .undef)
    else parameter name ids args.tail

def Frame.lookup (f : Frame) (h : Realm) (name : String) : Option V :=
  match parameter name f.params f.call.args with
  | some v => some v
  | none => SearchEffects.lookup h name

def Frame.key (f : Frame) (h : Realm) : Property → Option Key
  | .key k => some k
  | .variableIndex id => do
    let .primitive (.number x) ← f.lookup h id | none
    return Assign.indexKey (← SearchScripts.naturalIndex x)

def Frame.reference (f : Frame) (h : Realm) (name : String) (key : Property) :
    Option (ObjectId × Key) := do
  let .object i ← f.lookup h name | none
  return (i,← f.key h key)

def Instance.prototype : Instance → ObjectId
  | .array => ArrayScripts.arrayProto
  | .object => ArrayScripts.objectProto
  | .function => ArrayScripts.functionProto
  | .number => SearchScripts.Intrinsic.numberProto.id
  | .string => SearchScripts.Intrinsic.stringProto.id
  | .boolean => SearchScripts.Intrinsic.booleanProto.id

def Instance.test (kind : Instance) (h : Realm) : V → Option Bool
  | .object i => ArrayScripts.inherited (SearchEffects.project h) kind.prototype i
  | _ => some false

def functionObject (h : Realm) (id : ObjectId) : Bool :=
  ArrayScripts.isFunction id || (h.node id).any (fun o => o.prototype == some ArrayScripts.functionProto)

def typeName (h : Realm) : V → String
  | .primitive .undef => "undefined"
  | .primitive .null => "object"
  | .primitive (.flag _) => "boolean"
  | .primitive (.number _) => "number"
  | .primitive (.big _) => "bigint"
  | .primitive (.text _) => "string"
  | .symbol _ => "symbol"
  | .object i => if functionObject h i then "function" else "object"

def tagName : Datum → String
  | .undef => "Undefined"
  | .null => "Null"
  | .number _ => "Number"
  | .flag _ => "Boolean"
  | .text _ => "String"
  | .big _ => "BigInt"

def tag (h : Realm) : V → String
  | .symbol _ => "Symbol"
  | .primitive d => tagName d
  | .object i =>
    if i == SearchScripts.Intrinsic.math.id then "Math"
    else if i == SearchScripts.Intrinsic.json.id then "JSON"
    else if ArrayScripts.isArray (SearchEffects.project h) i then "Array"
    else if functionObject h i then "Function"
    else match h.extra.base.wrappers.find? (fun p => p.1 == i) with
      | some (_,wrapped) => tagName wrapped
      | none => "Object"

def stringValue (s : String) : V := .primitive (.text (Assignments.ascii s))

def Operand.eval (f : Frame) (h : Realm) : Operand → Option (V × Realm)
  | .scalar s => do return (.primitive (← s.eval),h)
  | .name id => do return (← f.lookup h id,h)
  | .receiver =>
    match f.call.thisArg with
    | .object i => some (.object i,h)
    | _ => none
  | .argCount => some (indexValue f.call.args.length,h)
  | .typeOf id => do return (stringValue (typeName h (← f.lookup h id)),h)
  | .tag id => do return (stringValue ("[object " ++ CallbackScripts.tag h (← f.lookup h id) ++ "]"),h)
  | .read id key => do
    let (i,k) ← f.reference h id key
    let (.normal x,t) ← SearchEffects.getProperty h i k | none
    return (x,t)

def number : V → Option Number
  | .primitive d => ArrayScripts.primitiveNumber d
  | _ => none

def integer (x : Number) : Option Int := do
  let value ← match ArraySearch.truncate x with
    | .negative n => some (Int.negSucc n)
    | .natural n => some (Int.ofNat n)
    | _ => none
  guard (value.natAbs ≤ 2^53 && x.strictEqual (.ofInt value))
  return value

def exactAdd (x y : Number) : Option Number := do
  if x = .negZero ∧ y = .negZero then return .negZero
  let n := (← integer x) + (← integer y)
  guard (n.natAbs ≤ 2^53)
  return .ofInt n

def comparable (x y : V) : Option (Number × Number) :=
  match x,y with
  | .primitive (.text _),.primitive (.text _) => none
  | _,_ => do return (← number x,← number y)

def decimalText (z : Int) : Text :=
  let digits := (Nat.toDigits 10 z.natAbs).map Char.toNat
  if z < 0 then 45 :: digits else digits

def stringPart : V → Option Text
  | .primitive (.text s) => some s
  | .primitive .undef => some (Assignments.ascii "undefined")
  | .primitive .null => some (Assignments.ascii "null")
  | .primitive (.flag b) => some (Assignments.ascii (if b then "true" else "false"))
  | .primitive (.number n) => NumberText.render n
  | .primitive (.big n) => some (decimalText n)
  | _ => none

def add : V → V → Option V
  | .primitive (.number a),.primitive (.number b) =>
    do return .primitive (.number (← exactAdd a b))
  | .primitive (.big a),.primitive (.big b) => some (.primitive (.big (a+b)))
  | .primitive (.text a),other => do return .primitive (.text (a ++ (← stringPart other)))
  | other,.primitive (.text b) => do return .primitive (.text ((← stringPart other) ++ b))
  | _,_ => none

def Operator.eval (op : Operator) (x y : V) : Option V := do
  match op with
  | .gt =>
    let (a,b) ← comparable x y
    return boolean (a.gt b)
  | .lt =>
    let (a,b) ← comparable x y
    return boolean (a.lt b)
  | .strict neg => return boolean (ArrayScripts.strict x y != neg)
  | .numericEq neg =>
    let .primitive (.number a) := x | none
    let .primitive (.number b) := y | none
    return boolean (a.strictEqual b != neg)
  | .add => CallbackScripts.add x y

def Test.eval (f : Frame) (h : Realm) : Test → Option (V × Realm)
  | .leaf operand => operand.eval f h
  | .binary op left right => do
    let (x,next) ← left.eval f h
    let (y,t) ← right.eval f next
    return (← op.eval x y,t)
  | .instanceOf arg kind => do
    let (v,t) ← arg.eval f h
    return (boolean (← kind.test t v),t)

def Part.eval (f : Frame) (h : Realm) (part : Part) : Option (V × Realm) := do
  let (v,t) ← part.test.eval f h
  return (if part.negated then boolean (!truth v) else v,t)

def Formula.eval (f : Frame) (h : Realm) (e : Formula) : Option (V × Realm) := do
  let (v,t) ← e.left.eval f h
  match e.rest with
  | none => return (v,t)
  | some (andOp,right) =>
    if truth v == andOp then right.eval f t else some (v,t)

end JsProof.Test262.CallbackScripts
