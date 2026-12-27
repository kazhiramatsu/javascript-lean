import TestNegativeLexicalCode
import TextValue

/-!
Comments and literal contexts. The byte reader starts at the first token
after the Script framing. No test names, metadata fields or expected
diagnostics are read. An unclosed comment requires explicit evidence
that no closing pair occurs anywhere in the remainder.
-/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Negative.LexicalErrors

local instance (priority := high) : BEq Char := ⟨fun a b => decide (a = b)⟩

private def afterSeparator : Input → Input
  | a :: b :: c :: rest =>
    if a.toNat == 226 && b.toNat == 128 && (c.toNat == 168 || c.toNat == 169) then
      Header.trim rest
    else a :: b :: c :: rest
  | cs => cs

private def terminal : Input → Bool
  | [] | ['\n'] | ['\r'] | ['\r', '\n'] => true
  | _ => false

private def sentenceTail : Nat → Input → Bool
  | 0, _ => false
  | n + 1, raw =>
    match Header.trim raw with
    | [] => true
    | '-' :: '-' :: '>' :: tail => terminal tail
    | ',' :: tail | '-' :: tail => sentenceTail n tail
    | body =>
      match Scopes.ident body with
      | some (_, rest) => sentenceTail n rest
      | none => false

private def prose (raw : Input) : Option Claim := do
  let (a, cs) ← Scopes.ident raw
  let (b, more) ← Scopes.ident cs
  guard (sentenceTail 28 more)
  return .pair ⟨a, b, Scopes.lineBreak cs⟩

/-- A slash after the multiplication operator must start an operand.
    The slash here immediately reaches a line terminator or end of input. -/
private def missingRegexp (raw : Input) : Option Claim := do
  let (_, cs) ← Scopes.ident raw
  let tail ← Header.takeText "*/" cs
  guard (terminal tail)
  return .gap .regexp true

private def afterBrace (raw : Input) : Option Input := do
  if let '{' :: cs := raw then return cs
  let (_, args) ← Scopes.ident (← Scopes.keyword "function" raw)
  Scopes.bodyStart args

private def innerHashbang (raw : Input) : Option Claim := do
  let body := Header.trim (← afterBrace raw)
  let rest ← Header.takeText "#!" body
  let endBody ← Scopes.punct "}" rest
  guard (Header.ends endBody)
  return .hashbang ⟨raw.length - body.length, .literal, .literal⟩

private def comment : Input → Option Claim
  | '/' :: '*' :: cs => some (.comment cs)
  | ';' :: tail => do
    let eol ← Header.takeText "-->" (Header.trim tail)
    guard (terminal eol)
    return .gap .htmlClose (Scopes.lineBreak tail)
  | '=' :: _ => some (.start '=')
  | '?' :: _ => some (.start '?')
  | cs => innerHashbang cs <|> missingRegexp cs <|> prose cs

private def quote (q : Char) := q == '\'' || q == '"'

private def unclosed (cs : Input) : Bool :=
  match cs with
  | [] | [';'] | '\n' :: _ | '\r' :: _ | ';' :: '\n' :: _ | ';' :: '\r' :: _ => true
  | _ => false

private def quoted (raw : Input) : Option Input := do
  let q :: cs := raw | none
  guard (quote q)
  let (_, rest) ← JsProof.Values.Text.quoted q cs
  return rest

private def stringStart (raw : Input) : Option Claim := do
  let q :: cs := raw | none
  guard (quote q)
  if unclosed cs then return .literal ⟨.quoted, .unterminated⟩
  let rest ← quoted raw
  let q₂ :: more := Header.trim rest | none
  guard (quote q₂)
  guard (unclosed more || (quoted (q₂ :: more)).any Header.ends)
  return .gap .quote (Scopes.lineBreak rest)

private def stringInit (raw : Input) : Option Claim := do
  let (_, cs) ← Scopes.ident (← Scopes.keyword "var" raw)
  let rhs ← Scopes.punct "=" cs
  stringStart (Header.trim rhs)

private def literalAssignment (raw : Input) : Option Claim := do
  let rest ← quoted raw
  let value ← Scopes.punct "=" rest
  let tail ← Scopes.number value
  guard (Header.ends tail)
  return .assignment .literal

/-- This is an ordinary quoted string *inside* a substitution. The raw
    characters of a backtick literal are not an ordinary quoted string. -/
private def substitution (raw : Input) : Option Claim := do
  let body ← Header.takeText "\x60$" raw
  let '{' :: cs := body | none
  let q :: '\\' :: a :: b :: q₂ :: '}' :: '\x60' :: tail := cs | none
  guard (quote q && q == q₂)
  guard ('0' ≤ a && a ≤ '7' && '0' ≤ b && b ≤ '7')
  guard (Header.ends tail)
  return .literal ⟨.quoted, .numericEscape⟩

def recognize (body : Input) : Option Claim :=
  let cs := afterSeparator body
  identifier cs <|> stringInit cs <|> stringStart cs <|> literalAssignment cs <|>
    substitution cs <|> comment cs

end JsProof.Test262.Negative.LexicalErrors
