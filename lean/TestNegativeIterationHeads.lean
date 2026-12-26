import TestNegativeIterationPatterns

/-!
An in/of separator, assignment operator or closing delimiter must actually
be present. The right operand of for-in is an Expression, unlike that of
for-of. In a lexical head, BoundNames is checked against simple var statements
in the body. The auxiliary lookahead tests preserve the raw spelling of
contextual keywords even when the decoded identifier is the same.
-/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Negative.IterationErrors

open Bindings (Tokens Context)

local instance (priority := high) : BEq Char := ⟨fun a b => decide (a = b)⟩
local instance (priority := high) : BEq String := ⟨fun a b => decide (a = b)⟩

private def body (bound : List String) : Tokens → Facts
  | .mark '{' :: .word kw :: .word w :: .mark ';' :: _ =>
    if kw.raw "var" then [.absent w.text bound] else []
  | .word kw :: .mark '[' :: .word _ :: .mark ']' :: .mark '=' :: _ =>
    if kw.raw "let" then [.statementLet true] else []
  | _ => []

private def right (op : Operator) (bound : List String) (xs : Tokens) : Facts :=
  match atom {} xs with
  | some (_, .mark ')' :: after) => body bound after
  | some (_, .mark ',' :: rest) =>
    match atom {} rest with
    | some (_, .mark ')' :: _) => [.commaOnRight op]
    | _ => []
  | _ =>
    match xs with
    | .mark '{' :: .word _ :: .mark ';' :: .mark '}' :: .mark ')' :: _ =>
      [.afterShorthand ';']
    | _ => []

private def operatorOf (awaiting : Bool) (w : Names.Spelled) : Option (Operator × Observation) :=
  if w.text == "of" then
    some (if awaiting then .asyncValues else .values, .separator w "of")
  else if !awaiting && w.text == "in" then some (.keys, .separator w "in")
  else none

private def declarator (ctx : Context) (xs : Tokens) :
    Option (Bindings.Binding × Bool × Bool × Tokens) := do
  let (b, rest) ← Bindings.binding xs
  let (init, _, tail) ← initialized ctx rest
  match tail with
  | .mark ',' :: .word _ :: more =>
    let (_, _, final) ← initialized ctx more
    return (b, init, true, final)
  | _ => some (b, init, false, tail)

private def declStart (ctx : Context) : Tokens → Option (Declaration × Facts × Tokens)
  | .word kw :: .word usingKw :: rest =>
    if kw.text == "await" && usingKw.text == "using" && ctx.asynchronous then
      some (.resource, [.separator kw "await", .separator usingKw "using"], rest)
    else
      let all := Bindings.TokenKind.word usingKw :: rest
      if kw.raw "var" then some (.variableDecl, [], all)
      else if kw.raw "let" || kw.raw "const" then some (.lexical, [], all)
      else if kw.text == "using" && usingKw.text != "of" && usingKw.text != "in" then
        some (.resource, [.separator kw "using"], all)
      else none
  | .word kw :: rest =>
    if kw.raw "var" then some (.variableDecl, [], rest)
    else if kw.raw "let" || kw.raw "const" then some (.lexical, [], rest)
    else none
  | _ => none

def declaration (ctx : Context) (awaiting : Bool) (ts : Tokens) : Option Facts := do
  let (kind, checks, after) ← declStart ctx ts
  let (bind, init, multi, tail) ← declarator ctx after
  let lexical := match kind with | .variableDecl => false | _ => true
  let bound := if lexical then bind.names else []
  let constraints := if lexical then [Observation.distinct bound, .absent "let" bound] else []
  let facts := checks ++ constraints ++ bind.rules.map Observation.rule ++ names ctx bind.names
  match tail with
  | .word w :: xs =>
    let (op, sep) ← operatorOf awaiting w
    return facts ++ [sep, .head op kind bind.target init multi] ++ right op bound xs
  | .mark ';' :: .word _ :: .mark ';' :: .mark ')' :: xs =>
    guard (!awaiting)
    return facts ++ body bound xs
  | .mark ';' :: .mark ';' :: .mark ')' :: xs =>
    guard (!awaiting)
    return facts ++ body bound xs
  | _ => none

private def lookahead (op : Operator) (xs rest : Tokens) : Facts :=
  match xs, atom {} rest with
  | .word w :: .word _ :: _, some (_, .mark ')' :: _) => [.bareLeft op w]
  | _, _ => []

private def assigned (ctx : Context) (awaiting : Bool) (ts : Tokens) : Option Facts := do
  let (shape, checks, .word w :: rest) ← target 8 ctx ts | none
  let (op, sep) ← operatorOf awaiting w
  return [.target shape, sep] ++ checks ++ lookahead op ts rest ++ right op [] rest

def loop (ctx : Context) : Tokens → Option Facts
  | .word kw :: rest => do
    guard (kw.raw "for")
    let (awaiting, ts) ← match rest with
      | .mark '(' :: ts => some (false, ts)
      | .word aw :: .mark '(' :: ts => do
        guard (ctx.asynchronous && aw.raw "await")
        some (true, ts)
      | _ => none
    match ts with
    | .mark ';' :: .word _ :: .mark ';' :: .mark ')' :: after => some (body [] after)
    | .word _ :: .mark '=' :: .digit _ :: .word op :: .mark '{' :: .mark '}' :: .mark ')' :: _ =>
      if op.raw "in" then some [.target .assignment] else none
    | _ => declaration ctx awaiting ts <|> assigned ctx awaiting ts
  | _ => none

/-- The lookahead excluding a let token followed by [ from an expression
    statement has no line-terminator escape. The declaration still requires
    a statement-list position. Braced lexical declarations are left alone. -/
private def wrappedStatement : Tokens → Facts
  | .word _ :: .mark ':' :: rest => body [] rest
  | .word kw :: .mark '(' :: .mark '{' :: .mark '}' :: .mark ')' :: rest =>
    if kw.raw "with" then body [] rest else []
  | _ => []

def singleStatement : Tokens → Option Facts
  | .word kw :: .mark '(' :: .word _ :: .mark ')' :: rest => do
    guard (kw.raw "if" || kw.raw "while")
    match rest with
    | .mark '{' :: xs => some (wrappedStatement xs)
    | _ => some (body [] rest)
  | .word kw :: rest => if kw.raw "do" then some (body [] rest) else none
  | _ => none

private def variableItems : Nat → Context → Tokens → Option (List String × Tokens)
  | 0, _, _ => none
  | n + 1, ctx, .word w :: rest => do
    let (_, _, tail) ← initialized ctx rest
    match tail with
    | .mark ';' :: more => some ([w.text], more)
    | .mark ',' :: more => do
      let (xs, tail) ← variableItems n ctx more
      return (w.text :: xs, tail)
    | _ => none
  | _ + 1, _, _ => none

def variableList (ctx : Context) : Tokens → Option (Facts × Tokens)
  | .word kw :: rest => do
    guard (kw.raw "var")
    let (vars, more) ← variableItems 12 ctx rest
    return (names ctx vars, more)
  | _ => none

private def catchBody (bound : List String) : Tokens → Facts
  | .word kw :: .word w :: .mark ';' :: _ =>
    if kw.raw "let" || kw.raw "const" then [.absent w.text bound] else []
  | .word kw :: .word w :: .mark '(' :: .mark ')' :: .mark '{' :: .mark '}' :: _ =>
    if kw.raw "function" then [.absent w.text bound] else []
  | _ => []

def caught (ctx : Context) : Tokens → Option Facts
  | .word kw :: .mark '{' :: .mark '}' :: .word handler :: .mark '(' :: ts => do
    guard (kw.raw "try" && handler.raw "catch")
    let (b, .mark ')' :: .mark '{' :: body) ← Bindings.binding ts | none
    return [.distinct b.names] ++ names ctx b.names ++ b.rules.map Observation.rule ++
        catchBody b.names body
  | _ => none

private def call : Tokens → Option Tokens
  | .word _ :: .mark '(' :: .mark ')' :: rest
  | .mark '(' :: .word _ :: .mark '(' :: .mark ')' :: .mark ')' :: rest => some rest
  | _ => none

/-- Parentheses retain the target type of the expression they enclose.
    An explicit semicolon after ++ prevents an ASI split into a valid
    following prefix update. -/
def callTarget : Tokens → Option Facts
  | .mark '+' :: ts => do
    let .mark ';' :: _ ← call ts | none
    return [.target .call]
  | ts => do
    match ← call ts with
    | .mark '=' :: _ | .mark '&' :: _ | .mark '+' :: .mark ';' :: _ => some [.target .call]
    | _ => none

end JsProof.Test262.Negative.IterationErrors
