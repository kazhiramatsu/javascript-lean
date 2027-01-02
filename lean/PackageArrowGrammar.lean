import Source

/-! Tokenize the unmodified declaration prefix of an emitted module.
    The expression grammar is the one from Source, whose parser is private.
    In particular neither an assignment, a comma expression nor a second
    arrow can be absorbed as the body of a concise arrow. -/
set_option backward.match.sparseCases false

namespace JsProof.Package.Arrow
open Source (Token Tokens Parsed)

private def scan (pos : Nat) (c : Char) (cs : List Char) :
    Result (List Char × List Char) := do
  if idStart c then return (c :: cs.takeWhile idPart, cs.dropWhile idPart)
  if digit c then
    let more := cs.takeWhile digit
    let 'n' :: rest := cs.dropWhile digit |
      reject "unsupported-literal" "expected a decimal BigInt" pos
    if (c == '0' && !more.isEmpty) || rest.head?.any idPart then
      reject "unsupported-literal" "invalid BigInt token" pos
    return (c :: more ++ ['n'], rest)
  match c, cs with
  | '=', '=' :: '=' :: rest => return (['=', '=', '='], rest)
  | '=', '>' :: rest => return (['=', '>'], rest)
  | '&', '&' :: rest => return (['&', '&'], rest)
  | '|', '|' :: rest => return (['|', '|'], rest)
  | '-', '-' :: _ | '+', '+' :: _ | '*', '*' :: _ | '/', '/' :: _ | '/', '*' :: _ =>
    reject "unsupported-token" "unsupported operator or comment" pos
  | _, _ =>
    if ['(', ')', '{', '}', ';', ',', '?', ':', '=', '+', '-', '*', '/'].contains c then
      return ([c], cs)
    reject "unsupported-token" "character outside the module grammar" pos

/-- Only ASCII bytes form tokens. CR and LF set a flag on the next token,
    including across spaces and repeated line breaks. -/
def lex (fuel pos : Nat) (line : Bool) (acc : Tokens) (cs : List Char) : Result Tokens :=
  match fuel, cs with
  | _, [] => .ok acc.reverse
  | 0, _ => reject "parser-limit" "lexer budget" pos
  | n+1, c :: rest => do
    if whitespace c then
      lex n (pos+1) (line || c == '\n' || c == '\r') acc rest
    else
      let (word, tail) ← scan pos c rest
      lex n (pos + word.length) false (⟨String.ofList word, pos, line⟩ :: acc) tail

def unexpected (ts : Tokens) (msg : String) : Result α :=
  reject "unsupported-syntax" msg (ts.head?.map Token.pos)

def starts (text : String) (ts : Tokens) := ts.head?.any (·.text == text)

def take (text : String) (ts : Tokens) : Result Tokens :=
  if starts text ts then .ok ts.tail else unexpected ts ("expected " ++ text)

private def binary : String → Option (Op × Nat)
  | "*" => some (.mul, 6)
  | "/" => some (.div, 6)
  | "+" => some (.add, 5)
  | "-" => some (.sub, 5)
  | "===" => some (.eq, 4)
  | "&&" => some (.andOp, 3)
  | "||" => some (.orOp, 2)
  | _ => none

mutual
  def expr : Nat → Nat → Tokens → Result (Parsed Expr)
    | 0, _, ts => reject "parser-limit" "expression depth" (ts.head?.map Token.pos)
    | _+1, _, [] => unexpected [] "expected an expression"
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
      if !identifier t.text then unexpected [t] "expected a literal or identifier"
      if starts "(" ts then
        let tail ← take "(" ts
        if starts ")" tail then return (.call t.text t.pos [], ← take ")" tail)
        let (args, rest) ← arguments n tail
        return (.call t.text t.pos args, rest)
      return (.var t.text t.pos, ts)

  private def infixes : Nat → Nat → Expr → Tokens → Result (Parsed Expr)
    | 0, _, _, ts => reject "parser-limit" "expression depth" (ts.head?.map Token.pos)
    | _+1, _, lhs, [] => .ok (lhs, [])
    | n+1, prec, lhs, t :: ts => do
      if t.text == "?" && prec ≤ 1 then
        let (yes, tail) ← expr n 1 ts
        let (no, rest) ← expr n 1 (← take ":" tail)
        return (.cond lhs yes no, rest)
      if let some (op, level) := binary t.text then
        if level ≥ prec then
          let (rhs, rest) ← expr n (level+1) ts
          return ← infixes n prec (.bin op lhs rhs) rest
      return (lhs, t :: ts)

  private def arguments : Nat → Tokens → Result (Parsed (List Expr))
    | 0, ts => reject "parser-limit" "too many arguments" (ts.head?.map Token.pos)
    | n+1, ts => do
      let (a, rest) ← expr n 1 ts
      if starts ")" rest then return ([a], ← take ")" rest)
      let (more, tail) ← arguments n (← take "," rest)
      return (a :: more, tail)
end

end JsProof.Package.Arrow
