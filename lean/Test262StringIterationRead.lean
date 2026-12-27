import Test262StringIterationRun
import Test262StringExpressionRead
import Test262StringCreationScan

/-! The iterator and its current result are distinct mutable variables.
Only earlier String bindings can appear in an expected expression.
No statement can replace next or forge the generator's internal slots. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 14000
namespace JsProof.Test262.StringIteration
abbrev lexAll := StringCreationScan.lexAll

namespace Parser
open TypedArrayBrands (Reader Tokens)
open StringScripts.Parser (Scope)
open Objects.Strings.Composition (Term)
open BigIntMethod.Parser (close)
open StringExpression.Parser (sum)

def want (env : Scope) : Reader (Option Term)
  | .word "undefined" :: xs => some (none,xs)
  | ts => do
    let (x,xs) ← sum env ts
    return (some x,xs)

def assertion (result key : String) : Tokens → Option Tokens
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: .word name ::
      .dot :: .word prop :: .comma :: tail => do
    guard (result = name ∧ prop = key)
    return tail
  | _ => none

def observation (env : Scope) (it out : String) : Reader Observation
  | .word r :: .gt :: .word i :: .dot :: .word "next" :: .lp :: .rp :: .semi :: xs => do
    guard (r = out ∧ i = it)
    let (v,tail) ← want env (← assertion out "value" xs)
    let .word flag :: rest ← assertion out "done" (← close none tail) | none
    guard (flag = "true" ∨ flag = "false")
    return (⟨v,decide (flag = "true")⟩,← close none rest)
  | _ => none

def observations (env : Scope) (it out : String) : Nat → Tokens → Option (List Observation)
  | _,[] => some []
  | 0,_ => none
  | n+1,ts => do
    let (x,tail) ← observation env it out ts
    return x :: (← observations env it out n tail)

def read : Nat → Scope → Tokens → Option Program
  | 0,_,_ => none
  | _+1,env,.word "var" :: .word it :: .gt :: .word ref :: .lb :: .word "Symbol" ::
      .dot :: .word "iterator" :: .rb :: .lp :: .rp :: .semi ::
      .word "var" :: .word out :: .semi :: tail => do
    guard (env.values.contains ref ∧ env.safe it ∧ env.safe out ∧ it ≠ out)
    let xs ← observations env it out tail.length tail
    guard (!xs.isEmpty)
    return ⟨[],.localText ref,xs⟩
  | n+1,env,.word "var" :: .word name :: .gt :: ts => do
    guard (env.safe name)
    let (x,.semi :: xs) ← sum env ts | none
    let p ← read n (env.bind name false) xs
    return {p with declarations := .localText name x :: p.declarations}
  | _,_,_ => none

end Parser

def parse (ts : Lex.Tokens) := Parser.read ts.length {} (ts.map Lex.Token.kind)

end JsProof.Test262.StringIteration
