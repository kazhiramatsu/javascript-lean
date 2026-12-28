import Test262RegExpResultRun
import Test262RegExpMatchErrorTerms

/-! Unique ordinary fields with literal keys. The grammar excludes
prototype literal syntax. Only numeric, string and plain identifier
keys are allowed. Getter bodies throw fresh harness errors. A nested
conversion method can only return a literal or throw directly. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 14000
namespace JsProof.Test262.RegExpResult.Parser
open TypedArrayBrands (Reader Tokens)
open Objects (Key)
open RegExpMatchError.Parser (raiseBody)
open BigIntMethod.Parser (blockEnd)

def key : Reader Key
  | .word name :: xs => do
    guard (name ≠ "__proto__" ∧ identifier name)
    return (PrimitiveHome.key name,xs)
  | .text s :: xs => do
    guard (Key.string s ≠ PrimitiveHome.key "__proto__")
    return (.string s,xs)
  | .decimal n :: xs => do
    guard (n < Objects.Arrays.maxLength)
    return (Objects.Assign.indexKey n,xs)
  | _ => none

def members (read : Reader (Key × A)) (names : List Key) :
    Nat → Reader (List (Key × A))
  | _,.rc :: xs => some ([],xs)
  | n+1,ts => do
    let ((k,v),xs) ← read ts
    guard (!names.contains k)
    match xs with
    | .rc :: tail => return ([(k,v)],tail)
    | .comma :: more =>
      let (rest,tail) ← members read (k :: names) n more
      return ((k,v) :: rest,tail)
    | _ => none
  | _,_ => none

def body : Reader StringCast.Method
  | .lp :: .rp :: .lc :: .word "return" :: xs => do
    let (d,tail) ← BoxedMethod.Parser.literal xs
    return (⟨none,.value d⟩,← blockEnd tail)
  | ts => do return (⟨none,.error⟩,← raiseBody ts)

def method (ts : Tokens) : Option (StringCast.Method × Tokens) :=
  match ts with
  | .colon :: .word "function" :: xs => body xs
  | _ => body ts

def conversion (ts : Tokens) : Option ((Key × StringCast.Entry) × Tokens) := do
  let (k,xs) ← StringCast.Parser.key ts
  let (m,rest) ← method xs
  return ((k,.method m),rest)

def value : Reader Cell
  | .lc :: xs => do
    let (fields,rest) ← members conversion [] 3 xs
    return (.data (.object fields),rest)
  | ts => do
    let (v,tail) ← BoxedMethod.Parser.literal ts
    return (.data (.datum v),tail)

def member : Reader (Key × Cell)
  | .word "get" :: xs => do
    let (k,tail) ← key xs
    return ((k,.poison),← raiseBody tail)
  | ts => do
    let (k,.colon :: xs) ← key ts | none
    let (v,tail) ← value xs
    return ((k,v),tail)

def field : Reader (Key × Entry)
  | .word "get" :: xs => do
    let (k,tail) ← key xs
    return ((k,.ordinary .poison),← raiseBody tail)
  | ts => do
    let (k,.colon :: xs) ← key ts | none
    if k = Objects.RegExpUnit.groupsKey then
      if let .lc :: inner := xs then
        let (fields,tail) ← members member [] 32 inner
        return ((k,.named fields),tail)
    let (v,tail) ← value xs
    return ((k,.ordinary v),tail)

end JsProof.Test262.RegExpResult.Parser
