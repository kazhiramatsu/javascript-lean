import Test262RegExpIndexViewInput

/-! Primitive index, length and type observations. Distinguish
the indices array, a nested pair and the original result. Assertion
messages may contain literal data only. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpIndexView.Parser
open TypedArrayBrands (Tokens Reader)
open BigIntMethod.Parser (close)

def target (ns : Names) : Reader Base
  | .word x :: .lb :: .decimal n :: .rb :: ts => do
    guard (ns.indices = some x && n ≤ 1)
    return (.pair n,ts)
  | .word x :: ts => do
    if ns.result = x then return (.result,ts)
    guard (ns.indices = some x)
    return (.container,ts)
  | _ => none

def point (ns : Names) (ts : Tokens) : Option (Base × Nat × Tokens) := do
  let (b,.lb :: .decimal k :: .rb :: .comma :: tail) ← target ns ts | none
  guard (k ≤ 1)
  return (b,k,tail)

def lengthQuery (ns : Names) (ts : Tokens) : Option (Query × Tokens) := do
  let (b,.dot :: .word "length" :: .comma :: tail) ← target ns ts | none
  match tail with
  | .decimal n :: rest => do
    guard (n ≤ 65536)
    return (.on b (.length n),rest)
  | .word ref :: .dot :: .word "length" :: rest => do
    guard (ref = ns.result)
    return (.on b .count,rest)
  | _ => none

def same (ns : Names) : Reader Query
  | .word "Object" :: .dot :: .word "getPrototypeOf" :: .lp :: ts => do
    let (b,.rp :: .comma :: .word "Array" :: .dot :: .word "prototype" :: tail) ←
      target ns ts | none
    return (.on b .prototype,tail)
  | .word "typeof" :: ts => do
    let (b,n,.text s :: tail) ← point ns ts | none
    return (.on b (.kind n s),tail)
  | .word ref :: .lb :: .decimal n :: .rb :: .comma :: .word "undefined" :: tail => do
    guard (ns.indices = some ref && n < 2)
    return (.on .container (.missing n),tail)
  | ts => do
    if let some q := lengthQuery ns ts then return q
    let (b,k,.decimal n :: tail) ← point ns ts | none
    guard (n ≤ 65536)
    return (.on b (.point k n),tail)

def own (ns : Names) (positive : Bool) : Reader Query
  | .word ref :: .dot :: .word "hasOwnProperty" :: .lp :: .text key :: .rp :: ts => do
    guard (ref = ns.result && Objects.Key.string key = Objects.RegExpIndices.key)
    return (.own positive,ts)
  | _ => none

def assertion (ns : Names) : Reader Query
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: ts => same ns ts
  | .word "assert" :: .lp :: .word "Array" :: .dot :: .word "isArray" :: .lp :: ts => do
    let (b,.rp :: tail) ← target ns ts | none
    return (.on b .array,tail)
  | .word "assert" :: .lp :: .bang :: ts => own ns false ts
  | .word "assert" :: .lp :: ts => own ns true ts
  | _ => none

def queries (ns : Names) : Nat → Tokens → Option (List Query)
  | _,[] => some []
  | n+1,ts => do
    let (q,rest) ← assertion ns ts
    let tail ← close none rest
    return q :: (← queries ns n tail)
  | 0,_ => none

end JsProof.Test262.RegExpIndexView.Parser
