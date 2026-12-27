import Test262StringConcatForward

/-! Distinguish the post-call loose comparison from the strict
exception guard. A forwarder must name the pristine intrinsic and
its inherited call method. Declaration order and hoisting are shared
with the direct concat reader. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 17000

namespace JsProof.Test262.StringConcatEffect
abbrev lexAll := StringLiteralScan.lexAll

namespace Parser
open TypedArrayBrands (Tokens Reader)
open Values (Datum)
open StringCaseChecks.Parser (diagnostic)

def primitives : Nat → Reader (List Datum)
  | 0 => fun _ => none
  | n+1 => fun ts => do
    if let .rp :: xs := ts then return ([],xs)
    let (x,tail) ← StringSplit.Parser.primitive ts
    match tail with
    | .rp :: xs => return ([x],xs)
    | .comma :: xs =>
      let (more,rest) ← primitives n xs
      return (x :: more,rest)
    | _ => none

def retain : Tokens → Option Program
  | .word "var" :: .word name :: .gt :: .word "new" :: .word "String" :: .lp ::
    .text original :: .rp :: .semi :: .word subject :: .dot :: .word "concat" :: .lp ::
    xs => do
    guard (Realm.scriptIdentifier name && name == subject)
    let (args,.semi :: .word "if" :: .lp :: .word object :: .equal false true ::
      .text expected :: .rp :: .lc :: body) ← primitives xs.length xs | none
    guard (name = object)
    let [] ← diagnostic [name] body | none
    return .retain ⟨name,original,args,expected⟩
  | _ => none

def handle (ts : Tokens) : Option Program := do
  let (s,env,.word "try" :: .lc :: .word "String" :: .dot :: .word "prototype" :: .dot ::
    .word "concat" :: .dot :: .word "call" :: .lp :: xs) ←
    StringLoan.Parser.scope "concat" ts | none
  let (args,.semi :: tail) ← StringCoercion.Parser.arguments env xs.length xs | none
  -- A line break before the hoisted var may insert an empty statement.
  let rest ← diagnostic [] tail
  let rest := match rest.reverse with | .semi :: rev => rev.reverse | _ => rest
  let (binder,expected) ← StringAbrupt.Parser.handler env rest
  return .handle ⟨s,args,binder,expected⟩

end Parser

def parse (ts : Lex.Tokens) : Option Program := do
  let xs := StringCalls.Parser.kinds false ts
  if let some p := Parser.retain xs then return p
  Parser.handle xs

end JsProof.Test262.StringConcatEffect
