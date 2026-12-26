import TestNegativeFunctionBodies

/-!
Line-sensitive productions are read from raw bytes. An escaped contextual
name can have the same StringValue as a keyword and still fail to match
that keyword. Script-level async followed by a line break and an ordinary
function declaration is deliberately left alone.
-/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Negative.FunctionErrors

open Scopes (Raw punct ident keyword emptyParams emptyBody bodyStart lineBreak)

local instance (priority := high) : BEq Char := ⟨fun a b => decide (a = b)⟩
local instance (priority := high) : BEq String := ⟨fun a b => decide (a = b)⟩

def valueStart (raw : Raw) : Raw :=
  let decl := do
    let (w, rest) ← ident raw
    guard (w.raw "var" || w.raw "let" || w.raw "const")
    let (_, tail) ← ident rest
    punct "=" tail
  (decl <|> keyword "void" raw <|> (do punct "," (← Scopes.digit raw))).getD raw

private def singleName (raw : Raw) : Option (Names.Spelled × Raw) := do
  let c :: cs := Header.trim raw | none
  let (w, tail) ← Names.readName c cs
  if let n :: ns := tail.rest then guard (n.toNat < 128 || Header.separator n ns)
  return (w, tail.rest)

/-- Header.trim covers ordinary ASCII gaps and comments. LS or PS can
    also occur as direct separators, taking three UTF-8 bytes each. -/
private def gap (raw : Raw) : Bool × Raw :=
  let tail := Header.trim raw
  match tail with
  | c :: cs =>
    if c.toNat == 226 && Header.separator c cs then (true, Header.trim (cs.drop 2))
    else (lineBreak raw, tail)
  | [] => (lineBreak raw, [])

private def arrowGap (raw : Raw) : Option Facts := do
  let head := valueStart raw
  let tail ← emptyParams head <|> (do
    let (_, rest) ← singleName head
    some rest)
  let (split, after) := gap tail
  let _ ← punct "=>" after
  return [.noLine .arrow split]

private def postfixGap (raw : Raw) : Option Facts := do
  let (_, rest) ← singleName raw
  let (split, after) := gap rest
  let tail ← punct "++" after <|> punct "--" after
  let _ ← punct ";" tail
  return [.noLine .postfix split]

private def asyncGap (raw : Raw) : Option Facts := do
  let head := valueStart raw
  let (w, next) ← singleName head
  guard (w.text == "async")
  let (split, tail) := gap next
  if (keyword "function" tail).isSome then
    guard (!split)
    return [.spelled w "async"]
  let params ← punct "(" tail
  let rest ← punct ")" params <|> (do
    let (_, more) ← ident params
    punct ")" more)
  let _ ← punct "=>" rest
  return [.spelled w "async", .noLine .asyncModifier split]

private def methodGap (raw : Raw) : Option Facts := do
  let head ← punct "{" (← punct "(" raw)
  let (w, rest) ← singleName head
  guard (w.text == "async")
  let (split, tail) := gap rest
  let (_, more) ← ident ((punct "*" tail).getD tail)
  let _ ← punct "(" more
  return [.spelled w "async", .noLine .asyncModifier split]

private def asyncArrowArgument (raw : Raw) : Option Facts := do
  let head ← punct "(" (← keyword "async" raw)
  let (_, assignment) ← ident head
  let initial ← punct "=" assignment
  let arrow ← keyword "await" initial <|> (do
    let params ← punct "(" initial
    punct ")" (← keyword "await" ((punct "..." params).getD params)))
  let more ← emptyBody (← punct "=>" arrow)
  let _ ← punct "=>" (← punct ")" more)
  return [.rule (.name {asynchronous := true} true "await")]

def functionStart (raw : Raw) : Option (Bool × Bool × Raw) := do
  let head := (punct "(" raw).getD raw
  let modifier := keyword "async" head
  if let some gap := modifier then guard (!lineBreak gap)
  let after ← keyword "function" (modifier.getD head)
  let star := punct "*" after
  let rest := star.getD after
  let args := ((ident rest).map Prod.snd).getD rest
  let body ← bodyStart args
  return (modifier.isSome, star.isSome, body)

private def generatorMethod (raw : Raw) : Option Raw := do
  let head ← punct "{" raw
  let first := (keyword "async" head).getD head
  let (_, args) ← ident (← punct "*" first)
  bodyStart args

private def generatorRule (raw : Raw) : Option Facts := do
  let start := valueStart raw
  let body ← generatorMethod start <|> (do
    let (_, true, body) ← functionStart start | none
    some body)
  let tail ← keyword "yield" body
  let (split, rest) := gap tail
  if (punct "*" rest).isSome then return [.yieldAt (.delegated split)]
  if (punct "?" rest).isSome then
    let _ ← keyword "yield" (← punct "?" rest)
    return [.yieldAt .conditionalTest]
  guard (!split)
  let more ← keyword "yield" (← punct "+" (← Scopes.digit rest))
  let _ ← Scopes.digit more
  return [.yieldAt .additiveRight]

private def property (raw : Raw) : Option (Bool × Raw) := do
  let (proto, after) ← (do
    let (name, rest) ← ident raw
    some (name.text == "__proto__", rest))
    <|> (do
      let q :: cs := Header.trim raw | none
      let (name, rest) ← JsProof.Values.Text.quoted q cs
      some (decide (name = [95,95,112,114,111,116,111,95,95]), rest))
  let val ← punct ":" after
  let tail ← Scopes.digit val <|> (do
    let (_, more) ← ident val
    some more)
  return (proto, tail)

/-- Only ordinary colon properties count. This code never traverses an
    assignment pattern, a computed name, an accessor or a spread. -/
private def prototypes : Nat → Nat → Raw → Option Nat
  | 0, _, _ => none
  | n + 1, count, raw => do
    let (isProto, more) ← property raw
    let next := if isProto then count + 1 else count
    if let some tail := punct "," more then return ← prototypes n next tail
    let endExpr ← punct ")" (← punct "}" more)
    guard (Header.ends endExpr)
    return next

private def prototypeCount (raw : Raw) : Option Facts := do
  let head ← punct "{" (← punct "(" raw)
  return [.literalPrototypeCount (← prototypes 8 0 head)]

def syntaxFacts (raw : Raw) : Facts :=
  (arrowGap raw <|> postfixGap raw <|> asyncGap raw <|> methodGap raw <|>
   asyncArrowArgument raw <|> generatorRule raw <|> prototypeCount raw).getD []

end JsProof.Test262.Negative.FunctionErrors
