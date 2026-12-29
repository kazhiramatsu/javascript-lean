import Test262ArrayShadowRun
import Test262KeyOperandLex

/-! Concrete Array.prototype syntax uses a reserved internal binding
that cannot be a source identifier. Limit accessible names to length
and actual Array indices. Only data and constant functions can appear
in descriptors. No setter body can store a callback environment. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
namespace JsProof.Test262.ArrayShadow
open Objects Values
open KeyOperand (K Tokens Reader)
open DescriptorScripts (Scalar)

abbrev lexAll := KeyOperand.lexAll

def scalar : Reader Scalar
  | .number n 0 :: ts => do
    guard (n ≤ 9007199254740991)
    return (.constant (.whole false n),ts)
  | .minus :: .number n 0 :: ts => do
    guard (n ≤ 9007199254740991)
    return (.constant (.whole true n),ts)
  | .word "undefined" :: ts => some (.constant .undef,ts)
  | .word "null" :: ts => some (.constant .null,ts)
  | .word "true" :: ts => some (.constant (.flag true),ts)
  | .word "false" :: ts => some (.constant (.flag false),ts)
  | .str s :: ts => some (.constant (.text s),ts)
  | _ => none

def elements : Nat → Reader (List (Option Scalar))
  | 0,_ => none
  | _+1,.rb :: ts => some ([],ts)
  | n+1,.comma :: ts => do
    let (xs,rest) ← elements n ts
    return (none::xs,rest)
  | n+1,ts => do
    let (s,more) ← scalar ts
    match more with
    | .rb :: tail => return ([some s],tail)
    | .comma :: xs =>
      let (ys,rest) ← elements n xs
      return (some s::ys,rest)
    | _ => none

def fieldName : Reader Text
  | .str s :: .colon :: ts => some (s,ts)
  | .word x :: .colon :: ts => some (Assignments.ascii x,ts)
  | _ => none

def fieldValue : Reader Term
  | .word "function" :: .lp :: .rp :: .lc :: .rc :: ts => some (.closure .empty,ts)
  | .word "function" :: .lp :: .rp :: .lc :: .word "return" :: ts => do
    let (v,.semi :: .rc :: xs) ← scalar ts | none
    return (.closure (.constant v),xs)
  | ts => do let (v,xs) ← scalar ts; return (.scalar v,xs)

def entries (prior : Term) (seen : List Text) : Nat → Reader Term
  | 0,_ => none
  | _+1,.rc :: ts => some (prior,ts)
  | n+1,ts => do
    let (key,more) ← fieldName ts
    guard (!seen.contains key && Objects.Properties.order.any (fun f => f.key == .string key))
    let (v,rest) ← fieldValue more
    let obj := DescriptorScripts.Expr.field prior key v
    match rest with
    | .rc :: tail => return (obj,tail)
    | .comma :: tail => entries obj (key::seen) n tail
    | _ => none

def descriptor : Reader Term
  | .lc :: ts => entries .literal [] 8 ts
  | .word x :: ts => do
    guard (BoundInvocation.identifier x)
    return (.name x,ts)
  | _ => none

def declaration : Reader Command
  | .word "var" :: .word x :: .eq :: .lb :: ts => do
    guard (BoundInvocation.identifier x)
    let (items,.semi :: rest) ← elements 48 ts | none
    return (.declare x (.array items),rest)
  | .word "var" :: .word x :: .eq :: .lc :: ts => do
    guard (BoundInvocation.identifier x)
    let (rhs,.semi :: rest) ← entries .literal [] 8 ts | none
    return (.declare x (.record rhs),rest)
  | _ => none

def target : Reader Term
  | .word "Array" :: .dot :: .word "prototype" :: ts => some (.name intrinsic,ts)
  | .word x :: ts => do
    guard (BoundInvocation.identifier x)
    return (.name x,ts)
  | _ => none

def asName : Reader Text
  | .number n 0 :: ts => do
    guard (n < Arrays.maxLength)
    return (NumberText.digits n,ts)
  | .str k :: ts => do
    guard (Key.string k == Assign.lengthKey || (Key.string k).arrayIndex.isSome)
    return (k,ts)
  | _ => none

def properties : Nat → Term → List Text → Reader Term
  | 0,_,_,_ => none
  | _+1,prior,_,.rc :: ts => some (prior,ts)
  | n+1,prior,seen,ts => do
    let (k,.colon :: more) ← (match ts with
      | .word "length" :: xs => some (Assignments.ascii "length",xs)
      | _ => asName ts) | none
    guard (!seen.contains k)
    let (d,tail) ← descriptor more
    let obj := DescriptorScripts.Expr.field prior k d
    match tail with
    | .rc :: rest => return (obj,rest)
    | .comma :: xs => properties n obj (k::seen) xs
    | _ => none

end JsProof.Test262.ArrayShadow
