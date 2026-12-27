import Test262StringCallInputs

/-! A comparison guards an entire throw statement. Both the tested
expression and every expression in the diagnostic are parsed. The
diagnostic may differ from the tested expression and has no effects
on a successful path. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 14000

namespace JsProof.Test262.StringCalls.Parser
open TypedArrayBrands (Reader Tokens)
open StringScripts.Parser (Scope)
open BigIntMethod.Parser (blockEnd close)
open BoxedMethod.Parser (literal)

def link (env : Scope) : Reader Link
  | .dot :: .word name :: .lp :: xs => do
    let m ← Method.resolve name
    let (args,rest) ← params env xs.length xs
    return (⟨m,args⟩,rest)
  | _ => none

def links (env : Scope) : Nat → Reader (List Link)
  | 0 => fun xs => some ([],xs)
  | n+1 => fun ts => do
    if let some (x,rest) := link env ts then
      let (more,tail) ← links env n rest
      return (x :: more,tail)
    return ([],ts)

def receiver (env : Scope) : Reader Input
  | .text s :: xs => some (.plain (datum (.text s)),xs)
  | .word "String" :: .lp :: xs => stringArg env false xs
  | .word "new" :: xs => construct env xs
  | .word "function" :: .lp :: .rp :: .lc :: xs => immediate xs
  | .word name :: xs => do
    guard (env.values.contains name)
    return (.plain (.name name),xs)
  | _ => none

def chain (env : Scope) : Reader Chain := fun ts => do
  let (x,xs) ← receiver env ts
  let (first,tail) ← link env xs
  let (rest,more) ← links env tail.length tail
  return (⟨x,first,rest⟩,more)

def more (env : Scope) : Nat → Reader (List Chain)
  | 0 => fun xs => some ([],xs)
  | n+1 => fun ts => do
    if let .sign false :: xs := ts then
      let (head,tail) ← chain env xs
      let (rest,last) ← more env n tail
      return (head :: rest,last)
    return ([],ts)

def expression (env : Scope) : Reader (Bool × Chain × List Chain) := fun ts => do
  let (inspect,xs) := match ts with | .word "typeof" :: xs => (true,xs) | _ => (false,ts)
  let (head,tail) ← chain env xs
  let (rest,last) ← more env tail.length tail
  return ((inspect,head,rest),last)

def diagnostic (env : Scope) : Tokens → Option Tokens
  | .text _ :: .sign false :: .lp :: xs => do
    let (_,.rp :: .rp :: rest) ← expression env xs | none
    blockEnd rest
  | .text _ :: .sign false :: xs => do
    let (_,.rp :: rest) ← expression env xs | none
    blockEnd rest
  | .text _ :: .rp :: xs => blockEnd xs
  | _ => none

def observe (env : Scope) : Reader Observation
  | .word "if" :: .lp :: xs => do
    let ((inspect,head,more),.equal true true :: tail) ← expression env xs | none
    let (want,.rp :: .lc :: .word "throw" :: .word "new" :: .word "Test262Error" ::
      .lp :: message) ← literal tail | none
    return (⟨inspect,head,more,.strict want⟩,← diagnostic env message)
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: xs => do
    let ((inspect,head,more),.comma :: tail) ← expression env xs | none
    let (want,last) ← literal tail
    return (⟨inspect,head,more,.same want⟩,← close none last)
  | _ => none

end JsProof.Test262.StringCalls.Parser
