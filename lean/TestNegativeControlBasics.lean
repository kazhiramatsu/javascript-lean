import TestNegativeControlScope

/-!
Additional Script statement boundaries. A required delimiter is diagnosed
only when the conflicting token is present. For a line-sensitive post-fix
operator, a following semicolon prevents a valid prefix update instead.
-/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Negative.ControlErrors

local instance (priority := high) : BEq Char := ⟨fun a b => decide (a = b)⟩

private def variableStatement : Tokens → Facts
  | .word kw _ :: .word _ _ :: .op k false :: _ =>
    if kw.raw "var" then [.required .afterVariable (some (.op k false))] else []
  | .word kw _ :: .word _ _ :: .word op false :: _ =>
    if kw.raw "var" && op.raw "in" then [.required .afterVariable (some (.word op false))] else []
  | .word kw _ :: .op .decrement _ :: _ =>
    if kw.raw "var" then [.missing .binding false] else []
  | _ => []

private def constants : Nat → Tokens → Facts
  | 0, _ => []
  | _ + 1, .word _ _ :: .sign ';' :: _
  | _ + 1, .word _ _ :: .sign ',' :: _ => [.missing .operand false]
  | n + 1, .word _ _ :: .sign '=' :: more =>
    match single more with
    | some (.sign ',' :: rest) => constants n rest
    | _ => []
  | _ + 1, _ => []

private def declarations : Tokens → Facts
  | .word kw _ :: .word w _ :: .sign c :: rest =>
    if kw.raw "let" && (c == ';' || c == '=') then [.absent "let" [w.text]]
    else if kw.raw "const" then constants 12 (.word w false :: .sign c :: rest)
    else []
  | _ => []

private def atSwitch : Tokens → Facts
  | .word kw _ :: head =>
    if kw.raw "switch" then
      match group head with
      | some (_, .sign '{' :: .word k _ :: .sign ':' :: rest) =>
        if k.raw "default" then declarations rest else []
      | some (_, .sign '{' :: .word k _ :: .word _ _ :: .sign ':' :: rest) =>
        if k.raw "case" then declarations rest else []
      | _ => []
    else []
  | _ => []

private def nameInFor : Tokens → Facts
  | .word decl _ :: .word _ _ :: .sign '=' :: .sign '{' :: .word _ _ :: .sign ':' ::
    .number _ :: .sign '}' :: .sign ';' :: .word loop _ :: .sign '(' :: .word name _ ::
    .word op _ :: .word _ _ :: .sign ')' :: _ =>
    if decl.raw "var" && loop.raw "for" && op.raw "in" then [.name (.name {} true name.text)]
    else []
  | _ => []

private def objectValue : Tokens → Facts
  | .word _ _ :: .sign '=' :: .sign '{' :: .word _ _ :: .sign ';' :: .sign '}' :: _ =>
    [.required .objectSeparator (some (.sign ';'))]
  | _ => []

private def afterDefinition : Tokens → Facts
  | .word kw _ :: .word _ _ :: .sign '(' :: .sign ')' :: .sign '{' :: .sign '}' ::
    .sign ';' :: rest => if kw.raw "function" then objectValue rest else []
  | _ => []

private def asi : Tokens → Facts
  | .sign '{' :: .number _ :: .number split :: _ => [.gap .numericStatements split]
  | .sign '{' :: .sign '}' :: .op .times _ :: _ => [.missing .operand false]
  | .sign '(' :: .sign '{' :: .sign '}' :: .sign ';' :: .sign ')' :: _ =>
    [.required .rightParen (some (.sign ';'))]
  | .word _ _ :: .op .increment split :: .sign ';' :: _
  | .word _ _ :: .op .decrement split :: .sign ';' :: _ => [.gap .postfixUpdate split]
  | .word kw _ :: .word _ _ :: .sign '=' :: .word _ _ :: .op .increment true ::
    .op .increment _ :: .word _ _ :: _ =>
      if kw.raw "var" then [.missing .assignmentTarget false] else []
  | _ => []

def basicFacts (ts : Tokens) : Facts :=
  let rest := preamble ts
  variableStatement rest ++ declarations rest ++ atSwitch rest ++
    nameInFor ts ++ objectValue rest ++ afterDefinition ts ++ asi rest

end JsProof.Test262.Negative.ControlErrors
