import TestNegativeFunctionTargets

/-!
Additional grammar boundaries anchored in a function or an object literal.
An implicit directive terminator requires a line break and a following
declaration token. No strictness is inferred from an escaped string.
-/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Negative.FunctionErrors

open Scopes (Raw punct keyword ident lineBreak emptyParams emptyBody bodyStart)

local instance (priority := high) : BEq Char := ⟨fun a b => decide (a = b)⟩

private def strictLiteral (raw : Raw) : Option Raw :=
  punct "\"use strict\"" raw <|> punct "'use strict'" raw

private def shorthandInDirective (raw : Raw) : Option Facts := do
  let (_, init) ← ident (← keyword "var" raw)
  let start ← punct ";" (← Scopes.digit (← punct "=" init))
  let (_, _, body) ← functionStart (← punct "(" start)
  let object ← punct "(" (← punct ";" (← strictLiteral body))
  let (name, after) ← ident (← punct "{" object)
  let _ ← punct ";" (← punct ")" (← punct "}" after))
  return [.rule (.name {alwaysStrict := true} false name.text)]

private def implicitDirective (body : Raw) : Option Facts := do
  let gap ← strictLiteral body
  guard (lineBreak gap)
  let (name, rest) ← ident (← keyword "var" gap)
  let _ ← punct ";" rest
  return checks {alwaysStrict := true} name.text

private def incompleteMethod (raw : Raw) : Option Facts := do
  let head ← punct "{" (← punct "(" raw)
  let named ← keyword "async" head <|> punct "*" head
  let (_, rest) ← ident named
  let c :: _ := Header.trim rest | none
  guard (c == '}' || 'a' ≤ c && c ≤ 'z' || 'A' ≤ c && c ≤ 'Z')
  return [.afterFunctionName c]

private def declarationGap (body : Raw) : Option Facts := do
  let (name, next) ← ident (← keyword "let" body)
  guard ((name.raw "await" || name.raw "yield") && !lineBreak next)
  let _ ← punct ";" (← Scopes.digit next)
  return [.separatedWords false]

private def firstByte (body : Raw) : Option Facts := do
  let c :: more := Header.trim body | none
  if c == '\\' then
    let escaped :: _ := more | none
    return [.escapeStart escaped]
  if c == '/' then
    let n :: _ := more | none
    guard (n != '*' && n != '/')
    return [.patternSlash (more.any fun next => next == '/')]
  if c == '#' then
    let _ ← ident more
    return [.rule (.privateId (decide (Header.trim more = more)))]
  guard (c == '&')
  return [.firstInBody c]

private def yieldIteration (generator : Bool) (body : Raw) : Option Facts := do
  guard generator
  let first ← keyword "yield" (← punct "(" (← keyword "for" body))
  let operand := (punct "*" first).getD first
  let (q :: cs) := Header.trim operand | none
  let (_, tail) ← JsProof.Values.Text.quoted q cs
  let final ← emptyBody (← keyword "in" tail)
  let _ ← punct ")" (← punct ";" (← punct ";" final))
  return [.forInitial true]

private def functionBoundary (raw : Raw) : Option Facts := do
  let (_, gen, body) ← functionStart raw
  implicitDirective body <|> declarationGap body <|> firstByte body <|> yieldIteration gen body

/-- The nested parameter list is parsed in the enclosing async context.
    The division-shaped sequence can be a regular expression after await.
    Either cover has the await restriction on arrow parameters. -/
private def nestedAwait (raw : Raw) : Option Facts := do
  let head ← emptyParams (← keyword "async" raw)
  let body ← punct "{" (← punct "=>" head)
  let (_, rest) ← ident (← punct "(" body)
  let literal ← keyword "await" (← punct "=" rest)
  let (_, middle) ← ident (← punct "/" literal)
  let (_, endLiteral) ← ident (← punct "/" middle)
  let _ ← punct "=>" (← punct ")" endLiteral)
  return [.rule (.name {asynchronous := true} false "await")]

def boundaries (raw : Raw) : Facts :=
  (functionBoundary raw <|> shorthandInDirective raw <|> incompleteMethod raw <|>
   nestedAwait raw).getD []

end JsProof.Test262.Negative.FunctionErrors
