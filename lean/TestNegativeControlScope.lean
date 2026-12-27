import TestNegativeControlShape

/-!
Script-only positions. No module import is inferred from ImportCall.
A name missing from a class is reported only after closing that class.
A top-level use of a private name has an empty private environment.
-/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Negative.ControlErrors

local instance (priority := high) : BEq Char := ⟨fun a b => decide (a = b)⟩

private def globalPrivate : Tokens → Facts
  | .word _ _ :: .sign '.' :: .sign '#' :: .word w _ :: _
  | .sign '(' :: .sign '(' :: .sign ')' :: .arrow :: .word _ _ :: .sign ')' ::
    .sign '(' :: .sign ')' :: .sign '.' :: .sign '#' :: .word w _ :: _
  | .sign '(' :: .sign '(' :: .sign ')' :: .arrow :: .sign '{' :: .sign '}' :: .sign ')' ::
    .sign '(' :: .sign ')' :: .sign '.' :: .sign '#' :: .word w _ :: _ =>
      [.privateAccess w.text []]
  | .sign '#' :: .word w _ :: .word op _ :: _ =>
    if op.raw "in" then [.privateAccess w.text []] else []
  | _ => []

private def metaAtTop : Tokens → Facts
  | .word kw _ :: .sign '.' :: .word name _ :: _ =>
    if kw.raw "new" && name.raw "target" then [.restricted .function false]
    else if kw.raw "super" then [.restricted .classBody false] else []
  | .word kw _ :: .sign '(' :: _ =>
    if kw.raw "super" then [.restricted .derivedConstructor false] else []
  | _ => []

private def scriptOnly : Tokens → Facts
  | .word kw _ :: .word _ _ :: _ | .word kw _ :: .quoted _ :: _
  | .word kw _ :: .sign '{' :: _ | .word kw _ :: .op .times _ :: _ =>
    if kw.raw "import" || kw.raw "export" then [.restricted .module false] else []
  | .word kw _ :: .sign '(' :: _ =>
    if kw.raw "function" then [.missing .functionName false]
    else if kw.raw "with" then [.withStatement] else []
  | .word kw _ :: .sign ':' :: _ | .word kw _ :: .sign ';' :: _ =>
    [.name (.name {} false kw.text)]
  | .sign '(' :: .word w _ :: .sign ')' :: _ =>
    if w.raw "debugger" then [.missing .expressionBeforeDebugger false] else []
  | .word _ _ :: .sign '.' :: .quoted _ :: _ => [.missing .methodName false]
  | .quoted _ :: .word op _ :: .sign '(' :: .word rhs _ :: .sign ')' :: _ =>
    if op.raw "in" then [.name (.name {} false rhs.text)] else []
  | _ => []

private def restrictedWith : Tokens → Facts
  | .word kw _ :: .word _ _ :: .sign '=' :: .sign '{' :: .word _ _ :: .sign '(' ::
    .word _ _ :: .sign ')' :: .sign '{' :: .word methodKw _ :: .sign '(' :: _ =>
    if kw.raw "var" && methodKw.raw "with" then [.withStatement] else []
  | _ => []

private def staticBody : Tokens → Facts
  | .word decl _ :: .word name _ :: .sign ';' :: _ =>
    if decl.raw "let" || decl.raw "var" then
      [.name (.name ⟨true, false, true⟩ true name.text)] else []
  | .word name _ :: .sign ';' :: _ | .word name _ :: .sign ':' :: _ =>
    [.name (.name ⟨true, false, true⟩ false name.text)]
  | _ => []

private def methodBegin : Tokens → Option Tokens
  | .word _ _ :: .sign '(' :: .sign ')' :: .sign '{' :: body => some body
  | .word status _ :: .word _ _ :: .sign '(' :: .sign ')' :: .sign '{' :: body =>
    if status.raw "static" then some body else none
  | _ => none

private def privateTest (declared : String) : Tokens → Facts
  | .word loop _ :: .sign '(' :: .sign '#' :: .word _ _ :: .word op _ :: rest =>
    if loop.raw "for" && op.raw "in" then
      match rest with
      | .word _ _ :: .sign ';' :: .sign ';' :: .sign ')' :: _ => [.forRelational true]
      | .sign '[' :: .sign ']' :: .sign ')' :: _ => [.missing .assignmentTarget false]
      | _ => []
    else []
  | .sign '#' :: .word field _ :: .word op _ :: rhs =>
    if op.raw "in" then
      match rhs with
      | .sign '#' :: .word _ _ :: .word _ _ :: _
      | .sign '(' :: .sign ')' :: .arrow :: _ => [.missing .operand false]
      | .sign '{' :: .sign '}' :: .sign '=' :: _ => [.missing .assignmentTarget false]
      | .sign '{' :: .sign '}' :: .sign ';' :: .sign '}' :: .sign '}' :: _ =>
        [.privateAccess field.text [declared]]
      | .word w _ :: .sign ';' :: _ => [.name (.name ⟨true, false, false⟩ false w.text)]
      | _ => []
    else []
  | _ => []

private def classBody : Tokens → Facts
  | .word cls _ :: .word _ _ :: .sign '{' :: ts =>
    if cls.raw "class" then
      match ts with
      | .word status _ :: .sign '{' :: body =>
        if status.raw "static" then staticBody body else []
      | .sign '#' :: .word field _ :: .sign ';' :: tail =>
        match methodBegin tail with
        | some body => privateTest field.text body
        | none => []
      | _ => []
    else []
  | _ => []

def scopeFacts (ts : Tokens) : Facts :=
  let ordinary := match ts with
    | .sign '{' :: body => globalPrivate body
    | .sign '(' :: .sign ')' :: .arrow :: .sign '{' :: body => metaAtTop body
    | _ => globalPrivate ts ++ metaAtTop ts
  ordinary ++ scriptOnly ts ++ restrictedWith ts ++ classBody ts

end JsProof.Test262.Negative.ControlErrors
