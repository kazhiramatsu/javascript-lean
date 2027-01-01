import FlowSyntax

/-!
Tokenize the strict module fragment. Token offsets count UTF-8 bytes.
Keep the LineTerminator flag through comments for restricted productions.
-/
set_option backward.match.sparseCases false
namespace JsProof.Flow.Reader

inductive Kind where
  | word (name : String)
  | privateId (name : String)
  | decimal (n : Nat)
  | bigint (n : Nat)
  | str (units : Values.Text)
  | op (b : Binary)
  | modify (b : Binary)
  | update (increment : Bool)
  | eq | arrow | bang | dot | question | colon | comma | semi
  | lp | rp | lb | rb | lc | rc
  deriving Repr, DecidableEq, Lean.ToExpr

structure Token where
  kind : Kind
  pos : Nat
  line : Bool
  deriving Repr, Lean.ToExpr

abbrev Tokens := List Token
abbrev Read (α : Type) := Tokens → Result (α × Tokens)

def failAt (ts : Tokens) (message : String) : Result α :=
  reject "flow-syntax" message (ts.head?.map Token.pos)

def expect (k : Kind) (message : String) (ts : Tokens) : Result Tokens :=
  match ts with
  | t :: rest => if t.kind = k then .ok rest else failAt ts message
  | [] => failAt ts message

private inductive Gap where
  | plain | line | block
  deriving DecidableEq

private def trivia : Gap → Bool → Nat → List Char → Result (Bool × Nat × List Char)
  | .block, _, p, [] => reject "flow-comment" "unterminated block comment" p
  | _, line, p, [] => .ok (line, p, [])
  | .block, line, p, '*' :: '/' :: cs => trivia .plain line (p+2) cs
  | .plain, line, p, '/' :: '/' :: cs => trivia .line line (p+2) cs
  | .plain, line, p, '/' :: '*' :: cs => trivia .block line (p+2) cs
  | mode, _, p, '\n' :: cs | mode, _, p, '\r' :: cs =>
    trivia (if mode = .block then mode else .plain) true (p+1) cs
  | mode, _, p, '\xe2' :: '\x80' :: '\xa8' :: cs
  | mode, _, p, '\xe2' :: '\x80' :: '\xa9' :: cs =>
    trivia (if mode = .block then mode else .plain) true (p+3) cs
  | mode, line, p, '\xef' :: '\xbb' :: '\xbf' :: cs => trivia mode line (p+3) cs
  | mode, line, p, c :: cs =>
    if mode ≠ .plain ∨ c = ' ' ∨ c = '\t' ∨ c = '\x0b' ∨ c = '\x0c' then
      trivia mode line (p+1) cs
    else .ok (line, p, c :: cs)

private def numeral (pos : Nat) (chars rest : List Char) : Result Kind := do
  if let some n := decimalBigInt chars then return .bigint n.toNat
  -- Keep DecimalLiteral within the unambiguous part of RoundMVResult.
  if !chars.all digit || chars.length > 20 || (chars.head? == some '0' && chars.length > 1)
      || rest.head? == some '.' then
    reject "flow-number" "expected a decimal integer of at most 20 digits or a BigInt" pos
  return .decimal (chars.foldl (fun n c => n * 10 + (c.toNat - 48)) 0)

private def token (p : Nat) (c : Char) (cs : List Char) :
    Result (Kind × Nat × List Char) := do
  if c = '#' then
    let first :: rest := cs | reject "flow-private" "missing private name" p
    if !idStart first then reject "flow-private" "expected a private identifier" p
    let name := first :: rest.takeWhile idPart
    return (.privateId (String.ofList name),p + 1 + name.length,rest.dropWhile idPart)
  if idPart c then
    -- Take the whole word, including an invalid suffix after a digit.
    let chars := c :: cs.takeWhile idPart
    let rest := cs.dropWhile idPart
    let k ← if digit c then numeral p chars rest else pure (.word (String.ofList chars))
    return (k, p + chars.length, rest)
  if c = '\'' ∨ c = '"' then
    let some (s, rest) := Values.Text.quoted c cs
      | reject "flow-string" "invalid strict string literal" p
    return (.str s, p + 1 + (cs.length - rest.length), rest)
  match c, cs with
  | '=', '=' :: '=' :: xs => return (.op .eq, p+3, xs)
  | '!', '=' :: '=' :: xs => return (.op .ne, p+3, xs)
  | '<', '=' :: xs => return (.op .le, p+2, xs)
  | '>', '=' :: xs => return (.op .ge, p+2, xs)
  | '&', '&' :: '=' :: xs => return (.modify .andOp, p+3, xs)
  | '|', '|' :: '=' :: xs => return (.modify .orOp, p+3, xs)
  | '?', '?' :: '=' :: xs => return (.modify .coalesce, p+3, xs)
  | '+', '=' :: xs => return (.modify .add, p+2, xs)
  | '-', '=' :: xs => return (.modify .sub, p+2, xs)
  | '*', '=' :: xs => return (.modify .mul, p+2, xs)
  | '/', '=' :: xs => return (.modify .div, p+2, xs)
  | '%', '=' :: xs => return (.modify .rem, p+2, xs)
  | '+', '+' :: xs => return (.update true, p+2, xs)
  | '-', '-' :: xs => return (.update false, p+2, xs)
  | '&', '&' :: xs => return (.op .andOp, p+2, xs)
  | '|', '|' :: xs => return (.op .orOp, p+2, xs)
  | '?', '?' :: xs => return (.op .coalesce, p+2, xs)
  | '=', '>' :: xs => return (.arrow, p+2, xs)
  | '*', '*' :: _
  | '=', '=' :: _ | '!', '=' :: _ =>
    reject "flow-token" "unsupported operator" p
  | _, _ =>
    let k ← match c with
      | '+' => pure (.op .add)
      | '-' => pure (.op .sub)
      | '*' => pure (.op .mul)
      | '/' => pure (.op .div)
      | '%' => pure (.op .rem)
      | '<' => pure (.op .lt)
      | '>' => pure (.op .gt)
      | '=' => pure .eq
      | '!' => pure .bang
      | '.' => pure .dot
      | '?' => pure .question
      | ':' => pure .colon
      | ',' => pure .comma
      | ';' => pure .semi
      | '(' => pure .lp
      | ')' => pure .rp
      | '[' => pure .lb
      | ']' => pure .rb
      | '{' => pure .lc
      | '}' => pure .rc
      | _ => reject "flow-token" "unsupported character" p
    return (k, p+1, cs)

private def scan (p : Nat) (out : Tokens) : Nat → List Char → Result Tokens
  | 0, _ => reject "flow-limit" "lexer limit" p
  | n+1, cs => do
    let (line, start, rest) ← trivia .plain false p cs
    let c :: tail := rest | return out.reverse
    let (k, stop, more) ← token start c tail
    scan stop (⟨k, start, line⟩ :: out) n more

def lex (source : String) : Result Tokens :=
  scan 0 [] (source.utf8ByteSize + 1) (bytes source)

end JsProof.Flow.Reader
