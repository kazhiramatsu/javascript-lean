import Test262NumberSurfaceTerms

set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.NumberSurface
open BoundInvocation (Input)
open PrototypeGuards (consume bool)
open PrototypeGlobals (finish)
open Assignments (ascii)

def frozenSuffix (k : Constant) (ts : Input) : Option Unit := do
  let [] ← consume [.word "verifyNotWritable",.lp,.word k.owner,.comma,.str (ascii k.name),
    .rp,.semi,.word "verifyNotConfigurable",.lp,.word k.owner,.comma,.str (ascii k.name),
    .rp,.semi] ts | none
  return ()

def descriptor (name : String) (ts : Input) : Option Program := do
  guard (localName name)
  let .word owner :: .comma :: .str prop :: .rp :: .semi :: body ←
      consume [.word "Object",.dot,.word "getOwnPropertyDescriptor",.lp] ts | none
  let k ← constant owner prop
  let (setter,xs) ← attributeValue name "set" body
  let (getter,ys) ← attributeValue name "get" xs
  let (value,zs) ← attributeValue name "value" ys
  frozenSuffix k (← consume [.word "verifyNotEnumerable",.lp,.word owner,.comma,.str prop,
    .rp,.semi] zs)
  return .snapshot k setter getter value

def unchanged (name owner prop : String) (ts : Input) : Option Program := do
  guard (localName name)
  let k ← constant owner (ascii prop)
  let .number n :: rest ← consume [.word "verifyNotWritable",.lp,.word owner,
    .comma,.str (ascii prop),.comma,.word "null",.comma] ts | none
  let [] ← finish (← consume [.rp,.semi,.word "assert",.dot,.word "sameValue",.lp,
    .word owner,.dot,.word prop,.comma,.word name] rest) | none
  return .unchanged k n

def deletion (owner : String) (prop : Values.Text) (ts : Input) : Option Program := do
  let k ← constant owner prop
  let .word status :: tail ← consume [.word "try",.lc,.word "assert",.dot,.word "sameValue",
    .lp,.word "delete",.word owner,.dot,.word k.name,.comma] ts | none
  let (x,body) ← PrototypeGuards.caught (← finish tail)
  guard (localName x)
  let check ← consume [.word "assert",.lp,.word x,.word "instanceof",.word "TypeError"] body
  let [.rc] ← finish check | none
  return .deletion k (← bool status)

def testFinite (k : Constant) (n : Nat) (ts : Input) : Option Program := do
  let body ← consume [.word "assert",.lp] ts
  let (expected,rest) := match body with
    | .bang :: tail => (false,tail)
    | _ => (true,body)
  let [] ← finish (← consume [.word "isFinite",.lp,.word k.owner,.dot,
    .word k.name,.rp] rest) | none
  return .finite k (some n) expected

def aliasName : String → Option Alias
  | "parseInt" => some .parseInt
  | "parseFloat" => some .parseFloat
  | "NaN" => some .nan
  | _ => none

def together (first second : String) (ts : Input) : Option Program := do
  let .word w :: .comma :: .word "enumerable" :: .colon :: .word e :: .comma ::
      .word "configurable" :: .colon :: .word c :: rest ← consume [.word "verifyProperty",
        .lp,.word "Number",.comma,.str (ascii first),.comma,.lc,.word "writable",.colon]
        (← finish ts) | none
  match rest with
  | [.rc,.rp,.semi] | [.comma,.rc,.rp,.semi] =>
    return .linked (← aliasName first) (← aliasName second) (← bool w) (← bool e) (← bool c)
  | _ => none

end JsProof.Test262.NumberSurface
