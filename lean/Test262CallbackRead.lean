import Test262CallbackInputs

/-! Whole closed scripts. The declaration of the empty constructor and
its prototype replacement form one setup statement. No other reference
to this constructor is permitted except a direct, empty new call. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 9000

namespace JsProof.Test262.CallbackScripts
namespace Parser

private def endAssertion : Tokens → Option Tokens
  | [.rp] | [.comma,.text _,.rp] => some []
  | .rp :: .semi :: tail | .comma :: .text _ :: .rp :: .semi :: tail => some tail
  | _ => none

private def assertion : Reader Statement
  | .lp :: xs => do
    let (test,tail) ← expr xs
    return (.truth test,← endAssertion tail)
  | .dot :: .word "throws" :: .lp :: .word ctor :: .comma :: .word "function" ::
      .lp :: .rp :: .lc :: xs => do
    let (.call c,.semi :: .rc :: tail) ← expr xs | none
    return (.throws (← SearchEffects.Parser.errorKind ctor) c,← endAssertion tail)
  | .dot :: .word which :: .lp :: ts => do
    guard (which = "sameValue" ∨ which = "notSameValue")
    let (x,.comma :: xs) ← expr ts | none
    let (y,tail) ← expr xs
    return (.same (which == "notSameValue") x y,← endAssertion tail)
  | _ => none

private def store (xs : Tokens) : Option (Statement × Tokens) := do
  let (base,tail) ← base xs
  guard (SearchEffects.Parser.storage base)
  if let .dot :: .word method :: .gt :: rest := tail then
    if let some tag := SearchEffects.Parser.hookName method then
      let (program,.semi :: more) ← SearchEffects.Parser.function rest | none
      return (.setMethod base tag program,more)
  let (property,.gt :: rest) ← property tail | none
  let (value,.semi :: after) ← expr rest | none
  return (.write base property value,after)

def statement : Reader Statement
  | .word "assert" :: xs => assertion xs
  | .word "function" :: .word id :: xs => do
    guard (callbackName id)
    let (body,tail) ← callback xs
    match tail with
    | .semi :: rest => return (.declaration id body,rest)
    | _ => return (.declaration id body,tail)
  | .word "var" :: .word "Con" :: .gt :: .word "function" :: .lp :: .rp :: .lc ::
      .rc :: .semi :: .word "Con" :: .dot :: .word "prototype" :: .gt ::
      .word proto :: .semi :: xs => do
    guard (variableName proto)
    return (.setPrototype proto,xs)
  | .word "var" :: .word id :: .semi :: xs => do
    guard (variableName id)
    return (.uninitialized id,xs)
  | .word "var" :: .word id :: .gt :: xs => do
    guard (variableName id)
    let (v,.semi :: tail) ← expr xs | none
    return (.bind true id v,tail)
  | .word id :: .gt :: xs => do
    guard (variableName id)
    let (v,.semi :: tail) ← expr xs | none
    return (.bind false id v,tail)
  | xs => do
    if let some (d,rest) := SearchEffects.Parser.definition xs then return (.define d,rest)
    if let some result := store xs then return result
    -- Unparenthesized object and function expressions cannot start a statement.
    match xs with
    | .word "function" :: _ | .lc :: _ => none
    | _ => pure ()
    let (.call c,.semi :: tail) ← expr xs | none
    return (.skip c,tail)

private def statements : Nat → Tokens → Option (List Statement)
  | _, [] => some []
  | 0, _ => none
  | fuel+1, xs => do
    let (s,tail) ← statement xs
    return s :: (← statements fuel tail)

def all (ts : Lex.Tokens) := statements ts.length (ts.map Lex.Token.kind)

end Parser

def parse (ts : Lex.Tokens) : Option (List Statement) := Parser.all ts

end JsProof.Test262.CallbackScripts
