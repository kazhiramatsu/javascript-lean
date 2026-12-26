import TestNegativeFunctionGrammar

/-!
Restricted function and method headers. Outer flags govern a declaration
name. A named generator or async function expression receives its own flags.
The function body and the formal parameters have separate grammar contexts.
A use-strict directive must be literal and terminate before the next token.
-/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Negative.FunctionErrors

open Bindings (Tokens Context Definition Formals Parameter)

local instance (priority := high) : BEq Char := ⟨fun a b => decide (a = b)⟩
local instance (priority := high) : BEq String := ⟨fun a b => decide (a = b)⟩

structure Signature where
  kind : Definition := .function
  context : Context := {}
  owner : Context := {}
  name : Option String := none
  inObject : Bool := false
  inClass : Bool := false
  extra : Facts := []
  deriving Repr

structure Entry where
  context : Context
  method : Bool
  inClass : Bool
  facts : Facts
  parameters : List String
  body : Tokens
  deriving Repr

def checks (ctx : Context) (name : String) : Facts :=
  [.available name, .rule (.name ctx true name)]

private def directive : Tokens → Bool × Tokens
  | .directive :: .mark ';' :: more => (true, more)
  | .directive :: .mark '}' :: more => (true, .mark '}' :: more)
  | ts => (false, ts)

private def endParams (spec : Signature) (f : Formals) (tokens : Tokens) : Entry :=
  let (direct, body) := directive tokens
  let ctx := {spec.context with alwaysStrict := spec.context.alwaysStrict || direct}
  let owner := {spec.owner with alwaysStrict := ctx.alwaysStrict}
  let bound := Bindings.boundNames f.parameters
  let names := match spec.name with
    | none => []
    | some name => checks owner name
  let facts := spec.extra ++ names ++ f.rules.map Observation.rule ++
    [.rule (.params ctx.alwaysStrict spec.kind direct f.parameters)] ++
    bound.flatMap (checks ctx) ++
    f.operands.map (fun w => Observation.rule (.name ctx false w))
  ⟨ctx, spec.inObject, spec.inClass, facts, bound, body⟩

private def special (spec : Signature) : Tokens → Option (Facts × Formals × Tokens)
  | .word p :: .mark '=' :: .word w :: .mark '(' :: .mark ')' :: .mark ')' :: more => do
    guard (w.raw "super")
    return ([.rule (.superCall false)], {parameters := [.initialized [p.text]]}, more)
  | .word p :: .mark '=' :: .word w :: .mark '.' :: .word _ :: .mark ')' :: more => do
    guard (w.raw "super")
    return ([.superProperty spec.inObject], {parameters := [.initialized [p.text]]}, more)
  | .word p :: .mark '=' :: .word w :: .digit _ :: .mark ')' :: more => do
    guard (w.raw "await" && spec.context.asynchronous)
    return ([], {parameters := [.initialized [p.text]], operands := [w.text]}, more)
  | .mark '{' :: .word _ :: .mark ':' :: .word x :: .mark ',' :: .word y ::
    .mark '}' :: .mark ')' :: more => some ([], {parameters := [.pattern [x.text, y.text]]}, more)
  | _ => none

private def params (spec : Signature) (xs : Tokens) : Option (Facts × Formals × Tokens) :=
  (do
    let (f, more) ← Bindings.formals 10 xs
    return ([], f, more))
  <|> special spec xs

private def function (ctx : Context) (expression inClass : Bool) (ts : Tokens) :
    Option Entry := do
  let (asynchronous, more) ← match ts with
    | .word mod :: .word fn :: xs =>
      if mod.raw "async" && fn.raw "function" then some (true, xs)
      else if mod.raw "function" then some (false, Bindings.TokenKind.word fn :: xs)
      else none
    | .word fn :: xs => do
      guard (fn.raw "function")
      some (false, xs)
    | _ => none
  let (generator, first) := match more with
    | .mark '*' :: xs => (true, xs)
    | _ => (false, more)
  let (name, args) := match first with
    | .word id :: xs => (some id.text, xs)
    | _ => (none, first)
  let inner : Context := ⟨ctx.alwaysStrict, generator, asynchronous⟩
  let spec : Signature :=
    {context := inner, owner := if expression then inner else ctx,
      name := name, inClass := inClass}
  let .mark '(' :: xs := args | none
  let (facts, f, .mark '{' :: body) ← params spec xs | none
  return endParams {spec with extra := facts} f body

private def methodPrefix : Tokens → (Definition × Bool × Facts × Tokens)
  | .word mod :: .mark '(' :: xs =>
    (.method, false, [], .word mod :: .mark '(' :: xs)
  | .word mod :: xs =>
    if mod.text == "async" then (.method, true, [.spelled mod "async"], xs)
    else if mod.text == "get" then (.getter, false, [.spelled mod "get"], xs)
    else if mod.text == "set" then (.setter, false, [.spelled mod "set"], xs)
    else (.method, false, [], .word mod :: xs)
  | ts => (.method, false, [], ts)

def objectMethod (ctx : Context) (inClass : Bool) (ts : Tokens) : Option Entry := do
  let (kind, asynchronous, facts, xs) := methodPrefix ts
  let (generator, name) := match xs with
    | .mark '*' :: tail => (true, tail)
    | _ => (false, xs)
  let (extra, args) ← match name with
    | .hash _ :: .word _ :: .mark '(' :: more => some ([Observation.property .privateName], more)
    | .word _ :: .mark '(' :: more => some ([], more)
    | _ => none
  let inner : Context := ⟨ctx.alwaysStrict, generator, asynchronous⟩
  let spec : Signature :=
    {kind := kind, context := inner, owner := ctx,
      inObject := true, inClass := inClass, extra := facts ++ extra}
  let (items, f, .mark '{' :: body) ← params spec args | none
  return endParams {spec with extra := spec.extra ++ items} f body

/-- Expression-bodied arrows require positive evidence after the arrow.
    A leading string is a directive only inside a block. -/
private def arrowBody (spec : Signature) (f : Formals) : Tokens → Option Entry
  | .mark '{' :: body => some (endParams spec f body)
  | .digit _ :: _ | .word _ :: _ => some (endParams spec f [])
  | _ => none

private def arrow (ctx : Context) (inClass : Bool) (ts : Tokens) : Option Entry := do
  let (asyncArrow, rest) := match ts with
    | .word mod :: .mark '(' :: more =>
      if mod.text == "async" then (some mod, Bindings.TokenKind.mark '(' :: more)
      else (none, ts)
    | _ => (none, ts)
  let facts := match asyncArrow with
    | some mod => [Observation.spelled mod "async"]
    | none => []
  let head := {ctx with asynchronous := ctx.asynchronous || asyncArrow.isSome}
  let spec : Signature :=
    {kind := .arrow, context := head, owner := ctx,
      inClass := inClass, extra := facts}
  let (moreFacts, f, after) ← match rest with
    | .word w :: .arrow :: body => some ([], {parameters := [Parameter.simple w.text]}, body)
    | .dots :: .word w :: .arrow :: body =>
      some ([Observation.arrowRest false], {parameters := [.rest [w.text]]}, body)
    | .mark '(' :: xs => do
      let (more, params, .arrow :: body) ← params spec xs | none
      some (more, params, body)
    | _ => none
  let entry ← arrowBody {spec with extra := facts ++ moreFacts} f after
  let bodyCtx := {entry.context with generator := false, asynchronous := asyncArrow.isSome}
  return {entry with context := bodyCtx}

private def opening : Tokens → Bool × Tokens
  | .word kw :: .word _ :: .mark '=' :: rest =>
    if kw.raw "var" || kw.raw "let" || kw.raw "const" then (true, rest)
    else (false, [])
  | .digit _ :: .mark ',' :: rest => (true, rest)
  | .word kw :: rest => if kw.raw "void" then (true, rest) else (false, .word kw :: rest)
  | ts => (false, ts)

/-- A literal brace is an object only in an expression position. No block
    statement can produce a private-method observation. -/
def entry (ctx : Context) (inClass : Bool) (ts : Tokens) : Option Entry := do
  let (expression, rest) := opening ts
  if let some a := arrow ctx inClass rest then return a
  let (value, raw) := match rest with
    | .mark '(' :: xs => (true, xs)
    | _ => (expression, rest)
  match raw with
  | .mark '{' :: elements => do
    guard value
    objectMethod ctx inClass elements
  | _ => function ctx value inClass raw <|> arrow ctx inClass raw

end JsProof.Test262.Negative.FunctionErrors
