import Test262AccessorGetter
import Test262AccessorBranch

/-! The Array holder and explicit receiver are evaluated separately.
Inputs with array holes preserve the exact element positions. Only
indexed properties and length are read directly. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000

namespace JsProof.Test262.AccessorScripts.Parser
open Objects CallbackScripts

private def slots : Nat → Reader (List (Option Term))
  | _, .rb :: xs => some ([],xs)
  | fuel+1, .comma :: xs => do
    let (vs,tail) ← slots fuel xs
    return (none :: vs,tail)
  | fuel+1, xs => do
    let (v,rest) ← term xs
    match rest with
    | .rb :: tail => return ([some v],tail)
    | .comma :: more => do
      let (vs,tail) ← slots fuel more
      return (some v :: vs,tail)
    | _ => none
  | 0, _ => none

def input : Reader Input
  | .lb :: xs => do
    let (items,tail) ← slots xs.length xs
    return (.basic (.array items),tail)
  | .word id :: xs => do
    if localName id || callbackName id then
      if let some (k,tail) := property xs then return (.basic (.read (.name id) k),tail)
      return (.basic (.basic (.name id)),xs)
    SearchEffects.Parser.input (.word id :: xs)
  | xs => SearchEffects.Parser.input xs

private def call (v : Input) (m : ArrayCallback.Method) : Reader Call
  | .lp :: xs => do
    let (args,tail) ← SearchScripts.Parser.args input xs.length xs
    return (⟨m,v,none,args⟩,tail)
  | .dot :: .word "call" :: .lp :: xs => do
    let (receiver :: args,tail) ← SearchScripts.Parser.args input xs.length xs | none
    return (⟨m,v,some receiver,args⟩,tail)
  | _ => none

def expr : Reader CallbackScripts.Expr
  | .word name :: .dot :: .word "hasOwnProperty" :: .lp :: .decimal n :: .rp :: xs => do
    guard (localName name && n ≤ 2^53)
    return (.hasOwn (.name name) (.key (Assign.indexKey n)),xs)
  | xs => do
    let (v,tail) ← input xs
    if let .dot :: .word name :: more := tail then
      let (c,after) ← call v (← CallbackScripts.Parser.method name) more
      return (.call c,after)
    return (.input v,tail)

private def assertion : Reader Statement
  | .lp :: xs => do
    let (e,tail) ← expr xs
    return (.truth e,← endAssertion tail)
  | .dot :: .word "throws" :: .lp :: .word ctor :: .comma :: .word "function" ::
      .lp :: .rp :: .lc :: xs => do
    let (.call c,.semi :: .rc :: rest) ← expr xs | none
    return (.throws (← SearchEffects.Parser.errorKind ctor) c,← endAssertion rest)
  | .dot :: .word method :: .lp :: .word "typeof" :: xs => do
    guard (method == "sameValue" || method == "notSameValue")
    let (.basic (.read base k),.comma :: .text expected :: tail) ← input xs | none
    guard (expected == Assignments.ascii "undefined")
    let v : CallbackScripts.Expr := .input (.basic (.read base k))
    return (.same (method == "notSameValue") v (.input (.basic (.basic (.scalar (.constant .undef))))),
      ← endAssertion tail)
  | .dot :: .word method :: .lp :: xs => do
    guard (method == "sameValue" || method == "notSameValue")
    let (x,.comma :: more) ← expr xs | none
    let (y,tail) ← expr more
    return (.same (method == "notSameValue") x y,← endAssertion tail)
  | _ => none

private def write (xs : Tokens) : Option (Statement × Tokens) := do
  let (base,rest) ← term xs
  guard (SearchEffects.Parser.storage base)
  let (k,.gt :: more) ← property rest | none
  let (e,.semi :: tail) ← expr more | none
  return (.write base k e,tail)

def statement : Reader Statement
  | .word "assert" :: xs => assertion xs
  | .word "function" :: .word id :: xs => do
    guard (callbackName id)
    let (fn,more) ← callback xs
    match more with
    | .semi :: tail => return (.declaration id fn,tail)
    | _ => return (.declaration id fn,more)
  | .word "var" :: .word id :: .semi :: xs => do
    guard (localName id)
    return (.uninitialized id,xs)
  | .word "var" :: .word id :: .gt :: xs => do
    guard (localName id)
    let (v,.semi :: tail) ← expr xs | none
    return (.bind true id v,tail)
  | .word id :: .gt :: xs => do
    guard (localName id)
    let (v,.semi :: tail) ← expr xs | none
    return (.bind false id v,tail)
  | .word "function" :: _ | .lc :: _ => none
  | xs => do
    if let some (d,tail) := definition xs then return (.define d,tail)
    if let some (d,tail) := SearchEffects.Parser.definition xs then return (.define d,tail)
    if let some pair := write xs then return pair
    let (.call c,.semi :: tail) ← expr xs | none
    return (.skip c,tail)

end JsProof.Test262.AccessorScripts.Parser
