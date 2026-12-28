import Test262KeyIterationSeed

set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.KeyIteration
open BoundInvocation (Input Reader)
open Values (Text Datum)

def flag : Reader Bool
  | .word "true" :: rest => some (true,rest)
  | .word "false" :: rest => some (false,rest)
  | _ => none

def getter : Reader Datum
  | .word "function" :: .lp :: .rp :: .lc :: .rc :: rest => some (.undef,rest)
  | .word "function" :: .lp :: .rp :: .lc :: .word "return" :: ts => do
    let (v,.semi :: .rc :: rest) ← scalar ts | none
    return (v,rest)
  | _ => none

def field (f : Fields) : Reader Fields
  | .word "value" :: .colon :: ts => do
    guard (f.value.isNone && f.getter.isNone)
    let (d,rest) ← scalar ts
    return ({f with value := some d},rest)
  | .word "get" :: .colon :: ts => do
    guard (f.value.isNone && f.writable.isNone && f.getter.isNone)
    let (d,rest) ← getter ts
    return ({f with getter := some d},rest)
  | .word "enumerable" :: .colon :: ts => do
    guard f.enumerable.isNone
    let (b,rest) ← flag ts
    return ({f with enumerable := some b},rest)
  | .word "configurable" :: .colon :: ts => do
    guard f.configurable.isNone
    let (b,rest) ← flag ts
    return ({f with configurable := some b},rest)
  | .word "writable" :: .colon :: ts => do
    guard (f.writable.isNone && f.getter.isNone)
    let (b,rest) ← flag ts
    return ({f with writable := some b},rest)
  | _ => none

def members (f : Fields) : Nat → Reader Fields
  | _,.rc :: ts => some (f,ts)
  | 0,_ => none
  | n+1,ts => do
    let (g,rest) ← field f ts
    match rest with
    | .rc :: tail => return (g,tail)
    | .comma :: next => members g n next
    | _ => none

def site : Reader Site
  | .word "Array" :: .dot :: .word "prototype" :: rest => some (.arrays,rest)
  | .word "String" :: .dot :: .word "prototype" :: rest => some (.strings,rest)
  | .word x :: ts => do
    guard (BoundInvocation.identifier x)
    return (.variableName x,ts)
  | _ => none

def property : Reader Text
  | .dot :: .word x :: ts => some (Assignments.ascii x,ts)
  | .lb :: rest => do
    let (k,.rb :: ts) ← computed rest | none
    return (k,ts)
  | _ => none

def operation : Reader Setup
  | .word "Object" :: .dot :: .word "defineProperty" :: .lp :: ts => do
    let (obj,.comma :: more) ← site ts | none
    let (k,.comma :: .lc :: xs) ← computed more | none
    guard (safe k)
    let (d,.rp :: .semi :: rest) ← members {} 5 xs | none
    return (.define obj k d,rest)
  | ts => do
    if let some op := declaration ts then return op
    let (obj,more) ← site ts
    let (k,.eq :: xs) ← property more | none
    guard (safe k)
    let (v,.semi :: rest) ← scalar xs | none
    return (.update obj k v,rest)

def setup : Nat → Reader (List Setup)
  | 0,_ => none
  | n+1,ts => do
    if let .word "var" :: .word _ :: .eq :: .lb :: .rb :: .semi :: .word "for" :: _ := ts then
      return ([],ts)
    if let some (op,more) := operation ts then
      let (rest,tail) ← setup n more
      return (op::rest,tail)
    return ([],ts)

def boundNames : List Setup → List String
  | [] => []
  | .declare x (.child ctor _) :: rest => ctor::x::boundNames rest
  | .declare x _ :: rest => x::boundNames rest
  | _::rest => boundNames rest

end JsProof.Test262.KeyIteration
