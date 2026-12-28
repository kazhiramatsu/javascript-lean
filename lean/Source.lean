import Syntax

/- Total lexer and precedence parser for the ASCII ES module fragment.
   Refuse anything requiring ASI, comment handling or an implicit global. -/
set_option backward.match.sparseCases false

namespace JsProof.Source

structure Token where
  text : String
  pos : Nat
  afterLine : Bool
  deriving Repr

abbrev Tokens := List Token
abbrev Parsed (α : Type) := α × Tokens

private def span (p : Char → Bool) : List Char → List Char × List Char
  | [] => ([], [])
  | c :: cs => if p c then
      let (more, tail) := span p cs
      (c :: more, tail)
    else ([], c :: cs)

private def scan (pos : Nat) (c : Char) (cs : List Char) : Result (List Char × List Char) := do
  if idStart c then
    let (more, tail) := span idPart cs
    return (c :: more, tail)
  if digit c then
    let (more, tail) := span digit cs
    let 'n' :: rest := tail | reject "unsupported-literal" "expected a decimal BigInt" pos
    if (c == '0' && !more.isEmpty) || rest.head?.any idPart then
      reject "unsupported-literal" "invalid BigInt token" pos
    return (c :: more ++ ['n'], rest)
  match c, cs with
  | '=', '=' :: '=' :: rest => return (['=', '=', '='], rest)
  | '&', '&' :: rest => return (['&', '&'], rest)
  | '|', '|' :: rest => return (['|', '|'], rest)
  | '-', '-' :: _ | '+', '+' :: _ | '*', '*' :: _ | '/', '/' :: _ | '/', '*' :: _ =>
    reject "unsupported-token" "unsupported operator or comment" pos
  | _, _ =>
    if ['(', ')', '{', '}', ';', ',', '?', ':', '=', '+', '-', '*', '/'].contains c then
      return ([c], cs)
    reject "unsupported-token" "character outside the module grammar" pos

private def lex (fuel pos : Nat) (line : Bool) (acc : Tokens) (input : List Char) : Result Tokens :=
  match fuel, input with
  | _, [] => .ok acc.reverse
  | 0, _ => reject "parser-limit" "lexer budget" pos
  | n+1, c :: cs => do
    if whitespace c then
      lex n (pos+1) (line || c == '\n' || c == '\r') acc cs
    else
      let (word, rest) ← scan pos c cs
      lex n (pos + word.length) false (⟨String.ofList word, pos, line⟩ :: acc) rest

private def here (ts : Tokens) := ts.head?.map Token.pos

private def syntaxError (ts : Tokens) (msg : String) : Result α :=
  reject "unsupported-syntax" msg (here ts)

private def take (s : String) : Tokens → Result Tokens
  | t :: ts => if t.text == s then .ok ts else syntaxError [t] ("expected " ++ s)
  | [] => syntaxError [] ("expected " ++ s)

private def starts (s : String) (ts : Tokens) := ts.head?.any (·.text == s)

private def nameToken : Tokens → Result (Parsed Token)
  | t :: ts => if identifier t.text then .ok (t, ts)
    else reject "invalid-binding" "expected a strict-mode identifier" t.pos
  | [] => syntaxError [] "expected a name"

private def infixOp (s : String) : Option (Op × Nat) :=
  match s with
  | "*" => some (.mul, 6)
  | "/" => some (.div, 6)
  | "+" => some (.add, 5)
  | "-" => some (.sub, 5)
  | "===" => some (.eq, 4)
  | "&&" => some (.andOp, 3)
  | "||" => some (.orOp, 2)
  | _ => none

-- The structural counter only bounds parsing. It is unrelated to JS evaluation.
mutual
  private def expr : Nat → Nat → Tokens → Result (Parsed Expr)
    | 0, _, ts => reject "parser-limit" "expression depth" (here ts)
    | _+1, _, [] => syntaxError [] "expected an expression"
    | n+1, prec, t :: ts => do
      let (lhs, rest) ← atom n t ts
      infixes n prec lhs rest

  private def atom : Nat → Token → Tokens → Result (Parsed Expr)
    | 0, t, _ => reject "parser-limit" "expression depth" t.pos
    | n+1, t, ts => do
      if t.text == "(" then
        let (e, rest) ← expr n 1 ts
        return (e, ← take ")" rest)
      if t.text == "-" then
        let (e, rest) ← expr n 7 ts
        return (.neg e, rest)
      if t.text == "true" || t.text == "false" then
        return (.lit (.boolean (t.text == "true")), ts)
      if let some i := decimalBigInt (bytes t.text) then
        return (.lit (.big i), ts)
      if !identifier t.text then syntaxError [t] "expected a literal or identifier"
      if starts "(" ts then
        let tail ← take "(" ts
        if starts ")" tail then return (.call t.text t.pos [], ← take ")" tail)
        let (args, rest) ← arguments n tail
        return (.call t.text t.pos args, rest)
      return (.var t.text t.pos, ts)

  private def infixes : Nat → Nat → Expr → Tokens → Result (Parsed Expr)
    | 0, _, _, ts => reject "parser-limit" "expression depth" (here ts)
    | _+1, _, lhs, [] => .ok (lhs, [])
    | n+1, prec, lhs, t :: ts => do
      if t.text == "?" && prec ≤ 1 then
        let (yes, tail) ← expr n 1 ts
        let (no, rest) ← expr n 1 (← take ":" tail)
        return (.cond lhs yes no, rest)
      if let some (op, level) := infixOp t.text then
        if level ≥ prec then
          let (rhs, rest) ← expr n (level+1) ts
          return ← infixes n prec (.bin op lhs rhs) rest
      return (lhs, t :: ts)

  private def arguments : Nat → Tokens → Result (Parsed (List Expr))
    | 0, ts => reject "parser-limit" "too many arguments" (here ts)
    | n+1, ts => do
      let (a, rest) ← expr n 1 ts
      if starts ")" rest then return ([a], ← take ")" rest)
      let (more, tail) ← arguments n (← take "," rest)
      return (a :: more, tail)
end

private def params : Nat → Tokens → Result (Parsed (List String))
  | 0, ts => reject "parser-limit" "too many parameters" (here ts)
  | n+1, ts => do
    let (id, rest) ← nameToken ts
    if starts ")" rest then return ([id.text], ← take ")" rest)
    let (more, tail) ← params n (← take "," rest)
    if more.contains id.text then reject "duplicate-binding" "duplicate parameter" id.pos
    return (id.text :: more, tail)

private def body : Nat → Tokens → Result (Parsed Expr)
  | 0, ts => reject "parser-limit" "too many local declarations" (here ts)
  | n+1, ts => do
    if starts "const" ts then
      let (id, tail) ← nameToken (← take "const" ts)
      let (init, tail) ← expr n 1 (← take "=" tail)
      let (rest, tail) ← body n (← take ";" tail)
      return (.bind id.text id.pos init rest, tail)
    let tail ← take "return" ts
    if tail.head?.any Token.afterLine then syntaxError tail "line terminator after return"
    let (e, tail) ← expr n 1 tail
    return (e, ← take "}" (← take ";" tail))

private def declaration (n : Nat) (ts : Tokens) : Result (Parsed Decl) := do
  let t :: _ := ts | syntaxError ts "expected a declaration"
  let exported := starts "export" ts
  let ts ← if exported then take "export" ts else pure ts
  let (name, ts) ← nameToken (← take "function" ts)
  let ts ← take "(" ts
  let (args, ts) ← if starts ")" ts then pure ([], ← take ")" ts) else params n ts
  let (e, ts) ← body n (← take "{" ts)
  return (⟨name.text, t.pos, exported, args, e⟩, ts)

private def declarations : Nat → Tokens → Result (List Decl)
  | _, [] => .ok []
  | 0, ts => reject "parser-limit" "too many declarations" (here ts)
  | n+1, ts => do
    let (f, tail) ← declaration n ts
    let rest ← declarations n tail
    if rest.any (·.name == f.name) then reject "duplicate-declaration" f.name f.offset
    return f :: rest

/-- Preserve byte offsets when the linked reader consumes an import prefix. -/
def parseAt (offset : Nat) (input : List Char) : Result (List Decl) := do
  let ts ← lex input.length offset false [] input
  if ts.isEmpty then reject "empty-module" "expected at least one declaration"
  declarations (4 * ts.length + 8) ts

def parseAll (source : String) : Result (List Decl) := parseAt 0 (bytes source)

end JsProof.Source
