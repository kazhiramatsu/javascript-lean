import TestNegativeFunctionRead

/-!
Names are checked at the direct lexical level. A nested block does not
conflict with the function's parameters. A nested ordinary function has
its own yield and await flags and inherits strictness.
-/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Negative.FunctionErrors

open Bindings (Tokens Context)

local instance (priority := high) : BEq Char := ⟨fun a b => decide (a = b)⟩
local instance (priority := high) : BEq String := ⟨fun a b => decide (a = b)⟩

private def privateMember (e : Entry) : Tokens → Facts
  | .word _ :: .mark '.' :: .hash _ :: .word w :: _
  | .mark '(' :: .mark '(' :: .mark ')' :: .arrow :: .word _ :: .mark ')' ::
    .mark '(' :: .mark ')' :: .mark '.' :: .hash _ :: .word w :: _
  | .mark '(' :: .mark '(' :: .mark ')' :: .arrow :: .mark '{' :: .mark '}' ::
    .mark ')' :: .mark '(' :: .mark ')' :: .mark '.' :: .hash _ :: .word w :: _ =>
      if e.inClass then [] else [.privateAccess w.text []]
  | _ => []

private def insideFunction (ctx : Context) : Tokens → Facts
  | .mark '(' :: .word fn :: .mark '(' :: .mark ')' :: .mark '{' ::
    .word decl :: .word n :: .mark ';' :: _ =>
    if fn.raw "function" && decl.raw "var" then
      checks {alwaysStrict := ctx.alwaysStrict} n.text
    else []
  | _ => []

private def afterCounter (ctx : Context) : Tokens → Facts
  | .word _ :: .mark '&' :: .digit _ :: .mark ';' :: rest =>
    match rest with
    | .word verb :: .mark '{' :: .dots :: tail =>
      if verb.raw "return" then insideFunction ctx tail else []
    | _ => insideFunction ctx rest
  | _ => []

/-- These are expressions enclosed by a complete pair of parentheses.
    An immediately following assignment could change an object literal into
    a destructuring assignment target, so an explicit semicolon is required. -/
private def shorthand (ctx : Context) : Tokens → Facts
  | .mark '(' :: .mark '{' :: .word w :: .mark '}' :: .mark ')' :: .mark ';' :: _ =>
    [.rule (.name ctx false w.text)]
  | .mark '(' :: .mark '{' :: .word _ :: .mark '=' :: .digit _ :: .mark '}' ::
    .mark ')' :: .mark ';' :: _ => [.property .initialized]
  | .mark '(' :: .mark '{' :: .digit _ :: .mark '}' :: .mark ')' :: .mark ';' :: _ =>
    [.property .number]
  | .mark '(' :: .mark '{' :: .mark '[' :: .word _ :: .mark ']' :: .mark '}' ::
    .mark ')' :: .mark ';' :: _ => [.property .computed]
  | _ => []

private def immediate (e : Entry) : Tokens → Facts
  | .word decl :: .word _ :: .mark '=' :: .mark '{' :: .mark '}' :: .mark ';' ::
    .word kw :: .mark '(' :: _ =>
    if decl.raw "var" && kw.raw "with" then [.withStatement e.context.alwaysStrict] else []
  | .word kw :: .word w :: .mark c :: _ =>
    if (kw.raw "let" || kw.raw "const") && (c == ';' || c == '=')
    then [.parameter w.text e.parameters]
    else if kw.raw "var" && (c == ';' || c == '=') then checks e.context w.text
    else if kw.raw "function" && c == '(' then checks e.context w.text
    else []
  | .word kw :: .mark '(' :: .mark ')' :: _ =>
    if kw.raw "super" then [.rule (.superCall false)] else []
  | .word kw :: .mark '.' :: .word _ :: _ =>
    if kw.raw "super" then [.superProperty e.method] else []
  | .word kw :: .mark ':' :: _ => [.rule (.name e.context false kw.text)]
  | .word kw :: .mark ';' :: _ =>
    if kw.raw "await" && e.context.asynchronous then [.awaitOperand false] else []
  | .word kw :: .mark '=' :: _ =>
    if kw.raw "yield" && e.context.generator then [.lhs .yielded]
    else [.rule (.name e.context true kw.text)]
  | .mark '(' :: .word kw :: .digit _ :: .mark ')' :: .mark '=' :: _ =>
    if kw.raw "await" && e.context.asynchronous then [.lhs .awaited] else []
  | _ => []

private def ownFacts (e : Entry) : Facts :=
  e.facts ++ immediate e e.body ++ privateMember e e.body ++
    shorthand e.context e.body ++ afterCounter e.context e.body

private def firstLevel (e : Entry) : Facts :=
  let main := ownFacts e
  if e.method || e.inClass then main
  else match entry e.context false e.body with
    | some inner => main ++ ownFacts inner
    | none => main

private def beforeFunctions : Nat → Tokens → Tokens
  | _, .word w :: .mark '(' :: .mark ')' :: .mark ';' :: rest =>
    if w.raw "$DONOTEVALUATE" then rest
    else .word w :: .mark '(' :: .mark ')' :: .mark ';' :: rest
  | n + 1, .word kw :: .word _ :: .mark '=' :: .digit _ :: .mark ';' :: ts
  | n + 1, .word kw :: .word _ :: .mark '=' :: .digit _ :: .digit _ :: .mark ';' :: ts
  | n + 1, .word kw :: .word _ :: .mark '=' :: .mark '"' :: .mark ';' :: ts =>
    if kw.raw "var" then beforeFunctions n ts else []
  | _, ts => ts

private def parameterSeparator : Tokens → Facts
  | .word kw :: .word _ :: .mark c :: _ =>
    if kw.raw "function" && (c == ',' || c == '.') then [.afterFunctionName c] else []
  | _ => []

private def staticFacts (xs : Tokens) : Facts :=
  let ctx : Context := ⟨true, false, true⟩
  let known := shorthand ctx xs
  match xs with
  | .word kw :: .word w :: .mark c :: _ =>
    if kw.raw "function" && c == '(' || kw.raw "var" && c == ';' ||
        kw.raw "using" && c == '=' then checks ctx w.text else known
  | .mark '(' :: .word w :: .arrow :: _ => checks ctx w.text
  | .mark '(' :: .mark '(' :: .word _ :: .mark '=' :: .word w ::
    .mark ')' :: .arrow :: _ =>
    if w.raw "await" then [.rule (.name ctx false w.text)] else known
  | _ => known

private def classHead : Tokens → Facts
  | .word cls :: .word _ :: .mark '{' :: .word _ :: .mark '=' :: .mark '{' :: xs =>
    if cls.raw "class" then
      match objectMethod {alwaysStrict := true} true xs with
      | some method => ownFacts method
      | none => []
    else []
  | .word cls :: .word _ :: .mark '{' :: .word status :: .mark '{' :: xs =>
    if cls.raw "class" && status.raw "static" then staticFacts xs else []
  | _ => []

private def deleteName : Tokens → Facts
  | .word kw :: .word w :: .mark ';' :: _
  | .word kw :: .mark '(' :: .mark '(' :: .word w :: .mark ')' :: .mark ')' ::
    .mark ';' :: _ =>
    if kw.raw "delete" && !Names.reserved w.text then [.deleteIdentifier] else []
  | _ => []

private def callHole : Tokens → Facts
  | .word kw :: .word _ :: .mark '(' :: .mark ')' :: .mark '{' :: .mark '}' ::
    .word _ :: .mark '(' :: .digit _ :: .mark ',' :: .mark ',' :: _ =>
    if kw.raw "function" then [.callArgument false] else []
  | _ => []

def functionFacts (ts : Tokens) : Facts :=
  let clean := beforeFunctions 2 ts
  let body := match entry {} false clean with
    | some e => firstLevel e
    | none => []
  body ++ classHead clean ++ parameterSeparator clean ++
    shorthand {} clean ++ deleteName clean ++ callHole clean

end JsProof.Test262.Negative.FunctionErrors
