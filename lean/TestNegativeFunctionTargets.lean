import TestNegativeFunctionSyntax

/-!
Positive update and assignment shapes. A target is selected only at the
start of the expression and only when the operator immediately follows
the complete target. A subsequent property selection prevents the match.
-/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Negative.FunctionErrors

open Scopes (Raw punct keyword ident emptyParams emptyBody bodyStart lineBreak)

local instance (priority := high) : BEq String := ⟨fun a b => decide (a = b)⟩

private def assignment (raw : Raw) : Option Raw := do
  Scopes.digit (← punct "=" raw)

private def update (raw : Raw) := punct "++" raw <|> punct "--" raw

private def emptyFunction (raw : Raw) : Option Raw := do
  let (_, _, body) ← functionStart raw
  punct "}" body

private def arrow (raw : Raw) : Option Facts := do
  let args := (keyword "async" raw).getD raw
  let body ← punct "=>" (← emptyParams args)
  let tail ← emptyBody body <|> (do punct ")" (← emptyBody (← punct "(" body)))
  let _ ← assignment tail
  return [.lhs .arrow]

private def tag (raw : Raw) : Option Raw := do
  let (_, first) ← ident raw
  let callee := ((do
    let (_, rest) ← ident (← punct "." first)
    some rest) : Option Raw).getD first
  punct "``" (← emptyParams callee)

private def assignmentExpr (raw : Raw) : Option Raw := do
  let (_, lhs) ← ident raw
  let (_, more) ← ident (← punct "=" lhs)
  return more

private def product (raw : Raw) : Option Raw := do
  let lhs ← keyword "yield" raw
  let (_, more) ← ident (← punct "*" lhs)
  return more

private def core (generator : Bool) (raw : Raw) : Option (Target × Raw) :=
  (do
    let after ← emptyFunction raw
    some (.functionExpr, after))
  <|> (do
    let after ← emptyBody (← keyword "class" raw)
    some (.classExpr, after))
  <|> (do
    let after ← emptyBody raw
    some (.block, after))
  <|> (do
    let after ← punct "/" (← Scopes.digit (← punct "/" raw))
    some (.literal, after))
  <|> (do
    let after ← punct "``" raw
    some (.literal, after))
  <|> (do
    let after ← tag raw
    some (.tag, after))
  <|> (do
    let after ← keyword "target" (← punct "." (← keyword "new" raw))
    some (.metaProperty, after))
  <|> (do
    let after ← keyword "meta" (← punct "." (← keyword "import" raw))
    some (.metaProperty, after))
  <|> (do
    guard generator
    let after ← keyword "yield" raw
    some (.yielded, after))

private def grouped (generator : Bool) (raw : Raw) : Option (Target × Raw) := do
  let body ← punct "(" raw
  let (kind, more) ← core generator body <|> (do
    let after ← assignmentExpr body
    some (Target.assigned, after))
  return (kind, ← punct ")" more)

private def write (generator : Bool) (raw : Raw) : Option Facts := do
  let early := update raw
  let lhs := early.getD raw
  let (kind, more) ← grouped generator lhs <|> core generator lhs
  if early.isSome then
    let _ ← punct ";" more
    return [.lhs kind]
  if (assignment more).isSome then return [.lhs kind]
  let _ ← punct ";" (← update more)
  return [.lhs kind]

private def escapedMeta (raw : Raw) : Option Facts := do
  let (w, rest) ← ident raw
  let (member, endName) ← ident (← punct "." rest)
  guard (w.text == "new" && member.text == "target")
  let _ ← punct ";" endName
  return [.spelled w "new", .spelled member "target"]

private def varPair (raw : Raw) : Option Raw := do
  let (_, first) ← ident (← keyword "var" raw)
  let (_, second) ← ident (← punct "," first)
  punct ";" (← assignment second)

/-- At the start of a top-level Script, yield has no generator grammar.
    In sloppy mode yield * x is a product, and yield x requires a separator.
    Never transfer either assertion to the body of a generator. -/
private def scriptYield (raw : Raw) : Option Facts := do
  let openGroup := punct "(" raw
  let first := openGroup.getD raw
  let shape ← (do
      let after ← product first
      some (Observation.lhs .product, after))
    <|> (do
      let head ← keyword "yield" first
      guard (!lineBreak head)
      let (_, tail) ← ident head
      some (Observation.separatedWords false, tail))
  let right ← if openGroup.isSome then punct ")" shape.2 else some shape.2
  let _ ← assignment right
  return [shape.1]

private def initializedTag (raw : Raw) : Option Raw := do
  let (_, init) ← ident (← keyword "const" raw)
  let head ← punct "=" init
  let rest ← emptyFunction head <|> (do
    let (_, args) ← ident (← punct "{" head)
    punct "}" (← emptyBody (← emptyParams args)))
  punct ";" rest

private def optionalTag (raw : Raw) : Option Facts := do
  let (_, head) ← ident ((initializedTag raw).getD raw)
  let tail ← punct "?." head
  let tagStart := ((ident tail).map Prod.snd).getD tail
  let _ ← punct "`" tagStart
  return [.tag true]

private def baseSuper (raw : Raw) : Option Facts := do
  let (_, head) ← ident (← keyword "class" raw)
  let body ← bodyStart (← keyword "constructor" (← punct "{" head))
  let _ ← emptyParams (← keyword "super" body)
  return [.rule (.superCall false)]

private def inFunction (raw : Raw) : Option Facts := do
  let (_, generator, body) ← functionStart raw
  let start := (varPair body).getD body
  write generator start <|> escapedMeta start

def targetFacts (raw : Raw) : Facts :=
  let start := (varPair raw).getD raw
  (write false start <|> arrow start <|> scriptYield start <|> optionalTag start <|>
    baseSuper start <|> inFunction start).getD []

end JsProof.Test262.Negative.FunctionErrors
