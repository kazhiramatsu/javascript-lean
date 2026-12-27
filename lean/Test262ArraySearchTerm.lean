import Test262ArraySearchSyntax

/-! Simple argument expressions, unmodified wrappers and integral keys.
The two arithmetic forms use exact powers of two and results no larger
than the largest safe integer. All other arithmetic is declined. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 9000

namespace JsProof.Test262.SearchScripts.Parser
open Objects Values

abbrev Tokens := List Lex.Kind
abbrev Reader (α : Type) := Tokens → Option (α × Tokens)

private def whole (neg : Bool) (n : Nat) (ts : Tokens) : Option (Scalar × Tokens) := do
  guard (n < 10^20)
  return (.constant (.whole neg n),ts)

private def magnitude (neg : Bool) : Reader Scalar
  | .decimal n :: xs => whole neg n xs
  | .fraction c e :: xs =>
    if Decimal.admitted c e then some (.decimal neg c e,xs) else none
  | .word "NaN" :: xs => some (.constant .nan,xs)
  | .word "Infinity" :: xs => some (.constant (.infinity neg),xs)
  | _ => none

-- A negative sign on a BigInt is supported. Unary plus on BigInt throws.
def scalar : Reader Scalar
  | .sign true :: .bigint z :: xs => some (.big (-z),xs)
  | .bigint z :: xs => some (.big z,xs)
  | .sign neg :: xs => magnitude neg xs
  | .text s :: xs => some (.constant (.text s),xs)
  | .word "true" :: xs => some (.constant (.flag true),xs)
  | .word "false" :: xs => some (.constant (.flag false),xs)
  | .word "null" :: xs => some (.constant .null,xs)
  | .word "undefined" :: xs => some (.constant .undef,xs)
  | .word "Number" :: .dot :: .word "MAX_SAFE_INTEGER" :: .sign true :: .decimal k :: xs => do
    guard (k ≤ ArraySearch.limit)
    whole false (ArraySearch.limit-k) xs
  | .word "Number" :: .dot :: .word field :: xs =>
    match field with
    | "MAX_SAFE_INTEGER" => whole false ArraySearch.limit xs
    | "POSITIVE_INFINITY" => some (.constant (.infinity false),xs)
    | "NEGATIVE_INFINITY" => some (.constant (.infinity true),xs)
    | "MAX_VALUE" => some (.constant .greatest,xs)
    | "MIN_VALUE" => some (.constant .least,xs)
    | _ => none
  | .word "Math" :: .dot :: .word "pow" :: .lp :: .decimal 2 :: .comma ::
      .decimal 32 :: .rp :: .sign true :: .decimal k :: xs => do
    guard (k ≤ 2^32)
    whole false (2^32-k) xs
  | .decimal k :: .sign true :: .word "Math" :: .dot :: .word "pow" :: .lp ::
      .decimal 2 :: .comma :: .decimal 32 :: .rp :: xs => do
    guard (k < 2^32)
    whole true (2^32-k) xs
  | xs => magnitude false xs

private def accepts (ctor : String) : Scalar → Bool
  | .constant (.text _) => ctor == "String"
  | .constant (.flag _) => ctor == "Boolean"
  | .constant .null | .constant .undef | .big _ => false
  | _ => ctor == "Number"

private def wrapper (ctor : String) : Reader Term
  | .rp :: xs =>
    match ctor with
    | "Object" => some (.emptyObject,xs)
    | "Boolean" => some (.box (.constant (.flag false)),xs)
    | "Number" => some (.box (.constant (.whole false 0)),xs)
    | "String" => some (.box (.constant (.text [])),xs)
    | _ => none
  | xs => do
    let (s,.rp :: rest) ← scalar xs | none
    guard (accepts ctor s)
    return (.box s,rest)

private def prototype : String → Option Intrinsic
  | "Array" => some .arrayProto
  | "Object" => some .objectProto
  | "Boolean" => some .booleanProto
  | "Number" => some .numberProto
  | "String" => some .stringProto
  | _ => none

def term : Reader Term
  | .lc :: .rc :: xs => some (.emptyObject,xs)
  | .lb :: .rb :: xs => some (.emptyArray,xs)
  | .word "new" :: .word ctor :: .lp :: xs => wrapper ctor xs
  | .word "Symbol" :: .lp :: .rp :: xs => some (.symbol none,xs)
  | .word "Symbol" :: .lp :: .text name :: .rp :: xs => some (.symbol (some name),xs)
  | .word owner :: .dot :: .word "prototype" :: xs => do
    return (.builtin (← prototype owner),xs)
  | .word "JSON" :: xs => some (.builtin .json,xs)
  | .word "Math" :: .dot :: .word "pow" :: xs => do
    let (s,rest) ← scalar (.word "Math" :: .dot :: .word "pow" :: xs)
    return (.scalar s,rest)
  | .word "Math" :: xs => some (.builtin .math,xs)
  | .word id :: xs => do
    if localName id then return (.name id,xs)
    let (s,rest) ← scalar (.word id :: xs)
    return (.scalar s,rest)
  | xs => do
    let (s,rest) ← scalar xs
    return (.scalar s,rest)

def key : Reader Key
  | .decimal i :: xs => if i ≤ 2^53 then some (Assign.indexKey i,xs) else none
  | .text units :: xs => if protectedKey units then some (.string units,xs) else none
  | .word "length" :: xs => some (Assign.lengthKey,xs)
  | _ => none

def property : Reader Property
  | .dot :: .word "length" :: xs => some (.key Assign.lengthKey,xs)
  | .lb :: .word name :: .rb :: xs =>
    if localName name then some (.variableIndex name,xs) else none
  | .lb :: .text units :: .rb :: xs =>
    if protectedKey units then some (.key (.string units),xs) else none
  | .lb :: xs => do
    let (.constant (.whole false n),.rb :: rest) ← scalar xs | none
    guard (n ≤ 2^53)
    return (.key (Assign.indexKey n),rest)
  | _ => none

end JsProof.Test262.SearchScripts.Parser
