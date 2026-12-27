import TestNegativeControlFlow

/-!
Positive delimiter observations for conditionals, do/while, try/catch,
switch cases and classic for statements. A for head is counted only over a
flat list of tokens, never across a nested function body. Top-level in and
certain object-expression semicolons have separate witnesses.
-/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Negative.ControlErrors

local instance (priority := high) : BEq Char := ⟨fun a b => decide (a = b)⟩

def preamble (ts : Tokens) : Tokens := (simpleStatement ts).getD ts

private def condition (ts : Tokens) : Facts :=
  match ts with
  | .sign '(' :: .sign ')' :: _ => [.missing .condition false]
  | .sign '(' :: .sign '{' :: .number _ :: .sign '}' :: .sign ')' :: _ =>
    [.missing .objectColon false]
  | _ => [.required .paren ts.head?]

private def ifBody (tail : Tokens) : Facts :=
  match group tail with
  | some (_, .word alt _ :: _) =>
    match group tail with
    | some (_, .word _ _ :: .sign '=' :: .number _ :: .word branch line :: _) =>
      if branch.raw "else" then [.gap .beforeElse line] else []
    | _ => if alt.raw "else" then [.missing .ifStatement false] else []
  | some (_, .sign '{' :: .sign '}' :: .sign ';' :: .word alt _ :: _) =>
    if alt.raw "else" then [.missing .ifStatement false] else []
  | _ => []

private def doEnd : Tokens → Facts
  | .word kw b :: rest =>
    if kw.raw "while" then condition rest else [.required .whileToken (some (.word kw b))]
  | ts => [.required .whileToken ts.head?]

private def doStatement (ts : Tokens) : Facts :=
  match ts with
  | .sign '{' :: .sign '}' :: more
  | .sign '{' :: .sign ';' :: .sign '}' :: more => doEnd more
  | .word kw _ :: .sign ';' :: more => if kw.raw "break" then doEnd more else []
  | .word kw _ :: .sign '(' :: .word _ _ :: .sign ')' :: [] =>
    if kw.raw "while" then [.missing .loopBody false] else []
  | _ =>
    match simpleStatement ts with
    | some more => doEnd more
    | none => []

private def catchHead : Tokens → Facts
  | .sign '(' :: .sign ')' :: _
  | .sign '(' :: .quoted _ :: .sign ')' :: _ => [.missing .catchParameter false]
  | _ => []

private def tryStatement : Tokens → Facts
  | .sign '{' :: .sign '}' :: .word kw br :: more =>
    if kw.raw "catch" then catchHead more
    else if kw.raw "finally" then [.required .block more.head?]
    else [.required .handler (some (.word kw br))]
  | .sign '{' :: .sign '}' :: more => [.required .handler more.head?]
  | .sign '{' :: .sign '{' :: .sign '}' :: .word kw _ :: _ =>
      if kw.raw "catch" || kw.raw "finally" then [.missing .precedingTry false] else []
  | .sign '{' :: .word kw _ :: .sign '{' :: .sign '}' :: .sign '}' :: _ =>
      if kw.raw "try" then [.required .handler (some (.sign '}'))] else []
  | .sign '{' :: .word kw _ :: .number br :: _ =>
      if kw.raw "throw" then [.gap .throwKeyword br] else []
  | .sign '{' :: .word kw _ :: _ =>
    if kw.raw "catch" || kw.raw "finally" then [.missing .precedingTry false] else []
  | ts => [.required .block ts.head?]

private def casesCount : Nat → Tokens → Option Nat
  | n, .sign '}' :: _ => some n
  | n, .word w _ :: .number _ :: .sign ':' :: rest =>
    if w.raw "case" then casesCount n rest else none
  | n, .word w _ :: .sign ':' :: rest =>
    if w.raw "default" then casesCount (n + 1) rest else none
  | n, .word _ _ :: .op .plusEq _ :: .number _ :: .sign ';' :: rest
  | n, .word _ _ :: .sign '=' :: .number _ :: .sign ';' :: rest => casesCount n rest
  | n, .word w _ :: .sign ';' :: rest => if w.raw "break" then casesCount n rest else none
  | _, _ => none

private def switchBody (ts : Tokens) : Facts :=
  match ts with
  | .sign '{' :: body =>
    let first := match body with
      | .word kw _ :: .sign ':' :: _ =>
        if kw.raw "case" then [Observation.missing .caseExpression false] else []
      | _ => []
    let count := (casesCount 0 body).toList.map Observation.switchDefaults
    .required .caseStart body.head? :: first ++ count
  | _ => [.required .block ts.head?]

private def switchStatement (ts : Tokens) : Facts :=
  match group ts with
  | none => condition ts
  | some ([], _) => [.missing .condition false]
  | some (_, rest) => switchBody rest

/-- The presence of an unexamined group, template or potential for-in/of
    operator prevents classification by semicolon count. -/
private def flatCount : Nat → Tokens → Option Nat
  | n, [] => some n
  | n, .sign ';' :: rest => flatCount (n + 1) rest
  | n, .word w _ :: rest =>
    if w.raw "in" || w.raw "of" then none else flatCount n rest
  | n, .sign '=' :: rest | n, .sign ',' :: rest | n, .number _ :: rest
  | n, .op _ _ :: rest => flatCount n rest
  | _, _ => none

private def objectStart : Tokens → Bool
  | .sign '{' :: .word _ _ :: .op .increment _ :: .sign ';' :: _
  | .sign '{' :: .word _ _ :: .sign '=' :: .number _ :: .sign ';' :: _ => true
  | .sign '{' :: .word kw _ :: .word _ _ :: .sign '=' :: .number _ :: .sign ';' :: _ =>
    kw.raw "var"
  | _ => false

private def afterSemicolon : Tokens → Bool
  | .sign ';' :: rest => objectStart rest || afterSemicolon rest
  | .word _ _ :: rest | .number _ :: rest | .sign '=' :: rest | .op _ _ :: rest =>
    afterSemicolon rest
  | _ => false

private def forIn : Tokens → Bool
  | .word _ _ :: .word op _ :: .word _ _ :: .sign ';' :: _
  | .number _ :: .word op _ :: .word _ _ :: .sign ';' :: _
  | .word _ _ :: .sign '?' :: .number _ :: .sign ':' :: .number _ :: .word op _ ::
    .sign '{' :: .sign '}' :: .sign ';' :: _
  | .quoted _ :: .word op _ :: .sign '{' :: .sign '}' :: .sign '?' :: .number _ ::
    .sign ':' :: .number _ :: .sign ';' :: _ => op.raw "in"
  | .word kw _ :: .word _ _ :: .word op _ :: .word _ _ :: .sign ';' :: _ =>
    kw.raw "var" && op.raw "in"
  | _ => false

private def forStatement (ts : Tokens) : Facts :=
  match group ts with
  | none => []
  | some (head, _) =>
    if objectStart head || afterSemicolon head then [.objectSemicolon true]
    else if forIn head then [.forRelational true]
    else (flatCount 0 head).toList.map Observation.classic

private def checkOne : Tokens → Facts
  | .word kw _ :: rest =>
    if kw.raw "if" then condition rest ++ ifBody rest
    else if kw.raw "while" then condition rest
    else if kw.raw "do" then doStatement rest
    else if kw.raw "try" then tryStatement rest
    else if kw.raw "catch" || kw.raw "finally" then [.missing .precedingTry false]
    else if kw.raw "switch" then switchStatement rest
    else if kw.raw "for" then forStatement rest
    else []
  | _ => []

def shapes (ts : Tokens) : Facts :=
  match ts with
  | .word kw _ :: .word _ _ :: .sign '(' :: .word _ _ :: .sign ')' :: .sign '{' :: body =>
    if kw.raw "function" then checkOne (preamble body) else []
  | _ => checkOne (preamble ts)

end JsProof.Test262.Negative.ControlErrors
