import ValueInput
import TextValue

/-!
A closed grammar of unary, strict module functions. Offsets count UTF-8
bytes in the supplied source. Only quoted text can contain non-ASCII bytes.
The expression parser distinguishes a syntactic boundary at parentheses
from an unparenthesized mix of logical and nullish operators.
-/

set_option backward.match.sparseCases false

namespace JsProof.Values.Source

private inductive Kind where
  | word (name : String)
  | decimal (magnitude : Nat)
  | bigint (magnitude : Int)
  | text (units : List Nat)
  | sign (negative : Bool)
  | dot | optional | comma | semi | question | colon
  | lp | rp | lb | rb | lc | rc
  | bang | gt
  | equal (strict negate : Bool)
  | logical (op : Logical)

private structure Token where
  kind : Kind
  pos : Nat
  line : Bool

private abbrev Tokens := List Token
private abbrev E := Tree Atom
private abbrev Parse := Tokens → Result (E × Tokens)

private def syntaxError (ts : Tokens) (why : String) : Result α :=
  reject "unsupported-syntax" why (ts.head?.map Token.pos)

-- Take the complete identifier-like run, including any suffix after a numeral.
-- A literal like 0nfoo cannot be split into a legal number and a second word.
private def wordEnd (acc : List Char) : List Char → List Char × List Char
  | [] => (acc.reverse, [])
  | c :: cs =>
    if idPart c then wordEnd (c :: acc) cs else (acc.reverse, c :: cs)

private def numeral (pos : Nat) (cs : List Char) : Result Kind := do
  if let some v := decimalBigInt cs then return .bigint v
  if !cs.all digit || (cs.head? == some '0' && cs.length != 1) then
    reject "unsupported-literal" "expected a decimal integer or BigInt" pos
  return .decimal (cs.foldl (fun n d => n * 10 + (d.toNat - 48)) 0)

private def scan (pos : Nat) (c : Char) (cs : List Char) :
    Result (Kind × Nat × List Char) := do
  if idPart c then
    let (chars, rest) := wordEnd [c] cs
    let kind ← if digit c then numeral pos chars else pure (.word (String.ofList chars))
    return (kind, pos + chars.length, rest)
  if c = '\'' ∨ c = '"' then
    let some (units, rest) := Text.quoted c cs
      | reject "unsupported-literal" "invalid or unsupported quoted string" pos
    return (.text units, pos + 1 + (cs.length - rest.length), rest)
  match c, cs with
  | '=', '=' :: '=' :: rest => return (.equal true false, pos+3, rest)
  | '!', '=' :: '=' :: rest => return (.equal true true, pos+3, rest)
  | '=', '=' :: rest => return (.equal false false, pos+2, rest)
  | '!', '=' :: rest => return (.equal false true, pos+2, rest)
  | '&', '&' :: rest => return (.logical .andOp, pos+2, rest)
  | '|', '|' :: rest => return (.logical .orOp, pos+2, rest)
  | '?', '?' :: rest => return (.logical .coalesce, pos+2, rest)
  | '?', '.' :: rest =>
    if rest.head?.any digit then
      reject "unsupported-token" "a decimal digit cannot follow optional chaining" pos
    return (.optional, pos+2, rest)
  | '+', '+' :: _ | '-', '-' :: _ =>
    reject "unsupported-token" "increment and decrement are unsupported" pos
  | _, _ =>
    let kind : Kind ← match c with
      | '+' => pure (.sign false)
      | '-' => pure (.sign true)
      | '!' => pure .bang
      | '>' => pure .gt
      | '.' => pure .dot
      | ',' => pure .comma
      | ';' => pure .semi
      | '?' => pure .question
      | ':' => pure .colon
      | '(' => pure .lp
      | ')' => pure .rp
      | '[' => pure .lb
      | ']' => pure .rb
      | '{' => pure .lc
      | '}' => pure .rc
      | _ => reject "unsupported-token" "character outside the module grammar" pos
    return (kind, pos+1, cs)

private def tokenize (pos : Nat) (line : Bool) (acc : Tokens) :
    Nat → List Char → Result Tokens
  | _, [] => .ok acc.reverse
  | 0, _ => reject "parser-limit" "lexical limit" pos
  | n+1, c :: cs => do
    if whitespace c then
      tokenize (pos+1) (line || c == '\n' || c == '\r') acc n cs
    else
      let (kind, endPos, rest) ← scan pos c cs
      tokenize endPos false (⟨kind, pos, line⟩ :: acc) n rest

-- The only nonlocal value names observed by this grammar.
private def binding (name : String) : Bool :=
  identifier name && !["Object", "Number", "NaN", "Infinity", "undefined"].contains name

private def bounded (n pos : Nat) (a : Atom) (rest : Tokens) : Result (E × Tokens) :=
  if n < 8 then .ok (.leaf a, rest)
  else reject "unsupported-index" "expected an integer index between 0 and 7" pos

private def access : Parse
  | ⟨.dot, _, _⟩ :: ⟨.word "length", _, _⟩ :: rest =>
    .ok (.leaf (.length false), rest)
  | ⟨.optional, _, _⟩ :: ⟨.word "length", _, _⟩ :: rest =>
    .ok (.leaf (.length true), rest)
  | ⟨.lb, _, _⟩ :: ⟨.decimal n, pos, _⟩ :: ⟨.rb, _, _⟩ :: rest =>
    bounded n pos (.unit false n) rest
  | ⟨.optional, _, _⟩ :: ⟨.lb, _, _⟩ :: ⟨.decimal n, pos, _⟩ :: ⟨.rb, _, _⟩ :: rest =>
    bounded n pos (.unit true n) rest
  | rest => .ok (.leaf .input, rest)

private def zero : Tokens → Option (Bool × Tokens)
  | ⟨.decimal 0, _, _⟩ :: rest => some (false, rest)
  | ⟨.sign negative, _, _⟩ :: ⟨.decimal 0, _, _⟩ :: rest => some (negative, rest)
  | _ => none

private def builtin (receiver arg : String) (ts : Tokens) : Result (E × Tokens) := do
  let ⟨.dot, _, _⟩ :: ⟨.word method, _, _⟩ :: ⟨.lp, _, _⟩ :: ⟨.word x, _, _⟩ :: rest := ts
    | syntaxError ts "expected a supported builtin call"
  if x != arg then syntaxError ts "expected the bound argument"
  match receiver, method, rest with
  | "Number", "isNaN", ⟨.rp, _, _⟩ :: tail => return (.leaf (.test .isNaN), tail)
  | "Number", "isFinite", ⟨.rp, _, _⟩ :: tail => return (.leaf (.test .isFinite), tail)
  | "Object", "is", ⟨.comma, _, _⟩ :: rhs =>
    let some (negative, ⟨.rp, _, _⟩ :: tail) := zero rhs | syntaxError rhs "expected signed zero"
    return (.leaf (.test (if negative then .isNegZero else .isPosZero)), tail)
  | _, _, _ => syntaxError ts "unsupported builtin or arguments"

private def primary (arg : String) (nested : Parse) : Parse
  | ⟨.lp, _, _⟩ :: ts => do
    let (e, ⟨.rp, _, _⟩ :: rest) ← nested ts | syntaxError ts "expected parenthesized expression"
    return (e, rest)
  | ⟨.text units, _, _⟩ :: rest => .ok (.leaf (.lit (.text units)), rest)
  | ⟨.bigint n, _, _⟩ :: rest => .ok (.leaf (.lit (.big n)), rest)
  | ⟨.sign true, _, _⟩ :: ⟨.bigint n, _, _⟩ :: rest => .ok (.leaf (.lit (.big (-n))), rest)
  | ⟨.decimal n, _, _⟩ :: rest => .ok (.leaf (.lit (.number false n)), rest)
  | ⟨.sign neg, _, _⟩ :: ⟨.decimal n, _, _⟩ :: rest => .ok (.leaf (.lit (.number neg n)), rest)
  | ⟨.sign neg, _, _⟩ :: ⟨.word "Infinity", _, _⟩ :: rest =>
    .ok (.leaf (.lit (.infinity neg)), rest)
  | ⟨.word name, pos, _⟩ :: rest =>
    if name = arg then access rest else
    match name with
    | "true" => .ok (.leaf (.lit (.flag true)), rest)
    | "false" => .ok (.leaf (.lit (.flag false)), rest)
    | "undefined" => .ok (.leaf (.lit .undef), rest)
    | "null" => .ok (.leaf (.lit .null), rest)
    | "NaN" => .ok (.leaf (.lit .nan), rest)
    | "Infinity" => .ok (.leaf (.lit (.infinity false)), rest)
    | "Object" | "Number" => builtin name arg rest
    | _ => reject "unbound-name" name pos
  | ts => syntaxError ts "expected an expression"

-- A leading ! consumes only a unary expression. In particular !x === null
-- cannot be reinterpreted as !(x === null).
private def unary (arg : String) (nested : Parse) : Nat → Parse
  | 0 => fun ts => syntaxError ts "unary limit"
  | n+1 => fun
    | ⟨.bang, _, _⟩ :: ts => do
      let (e, rest) ← unary arg nested n ts
      return (.neg e, rest)
    | ts => primary arg nested ts

private def comparison (strict : Bool) : Tokens → Option (Test × Tokens)
  | ⟨.word "null", _, _⟩ :: rest => some (if strict then .isNull else .isNullish, rest)
  | ⟨.word "undefined", _, _⟩ :: rest => if strict then some (.isUndefined, rest) else none
  | ts =>
    if strict then (zero ts).map fun p => (.isZero, p.2) else none

private def test (arg : String) (nested : Parse) (ts : Tokens) : Result (E × Tokens) := do
  let (e, rest) ← unary arg nested (ts.length + 1) ts
  match e, rest with
  | .leaf .input, ⟨.equal strict invert, _, _⟩ :: rhs =>
    let some (t, tail) := comparison strict rhs | syntaxError rhs "unsupported comparison"
    let value : E := .leaf (.test t)
    return (if invert then .neg value else value, tail)
  | .leaf (.length false), ⟨.gt, _, _⟩ :: ⟨.decimal n, pos, _⟩ :: tail =>
    bounded n pos (.longer n) tail
  | _, _ => return (e, rest)

private def more (op : Logical) (operand : Parse) : Nat → E → Parse
  | 0, _ => fun ts => syntaxError ts "logical expression limit"
  | n+1, left => fun ts => do
    if let ⟨.logical next, _, _⟩ :: rhs := ts then
      if op = next then
        let (right, tail) ← operand rhs
        return ← more op operand n (.bin op left right) tail
    return (left, ts)

private def conjunction (operand : Parse) (ts : Tokens) : Result (E × Tokens) := do
  let (e, rest) ← operand ts
  more .andOp operand (rest.length + 1) e rest

-- A ShortCircuitExpression is either a coalescing chain or a disjunction
-- of conjunctions. Only parentheses recurse into a new operator context.
private def logical (operand : Parse) (ts : Tokens) : Result (E × Tokens) := do
  let (first, rest) ← operand ts
  let fuel := rest.length + 1
  let (value, tail) ← match rest with
    | ⟨.logical .coalesce, _, _⟩ :: _ => more .coalesce operand fuel first rest
    | _ => do
      let (lhs, rest) ← more .andOp operand fuel first rest
      more .orOp (conjunction operand) fuel lhs rest
  if let ⟨.logical _, pos, _⟩ :: _ := tail then
    reject "mixed-logical" "parenthesize ?? when combining it with && or ||" pos
  return (value, tail)

private def expression (arg : String) : Nat → Parse
  | 0 => fun ts => syntaxError ts "conditional or parenthesis limit"
  | n+1 => fun ts => do
    let nested := expression arg n
    let (cond, rest) ← logical (test arg nested) ts
    if let ⟨.question, _, _⟩ :: rhs := rest then
      let (yes, ⟨.colon, _, _⟩ :: after) ← nested rhs | syntaxError rhs "expected conditional colon"
      let (no, tail) ← nested after
      return (.cond cond yes no, tail)
    return (cond, rest)

private def declaration (ts : Tokens) : Result (Decl × Tokens) := do
  let first :: _ := ts | syntaxError ts "expected a function declaration"
  let (exported, ts) := match ts with
    | ⟨.word "export", _, _⟩ :: rest => (true, rest)
    | _ => (false, ts)
  let ⟨.word "function", _, _⟩ :: ⟨.word name, namePos, _⟩ :: ⟨.lp, _, _⟩ ::
      ⟨.word arg, argPos, _⟩ :: ⟨.rp, _, _⟩ :: ⟨.lc, _, _⟩ :: ⟨.word "return", _, _⟩ ::
      start :: input := ts | syntaxError ts "expected function name(arg) { return expression; }"
  if !binding name then reject "invalid-binding" name namePos
  if !binding arg || arg == name then reject "invalid-binding" arg argPos
  if start.line then reject "unsupported-syntax" "line terminator after return" start.pos
  let (body, rest) ← expression arg (input.length + 2) (start :: input)
  let ⟨.semi, _, _⟩ :: ⟨.rc, _, _⟩ :: tail := rest
    | syntaxError rest "expected a semicolon followed by the closing brace"
  return (⟨name, first.pos, exported, arg, body⟩, tail)

private def declarations (acc : List Decl) : Nat → Tokens → Result (List Decl)
  | _, [] => .ok acc.reverse
  | 0, _ => reject "parser-limit" "declaration limit"
  | n+1, ts => do
    let (d, rest) ← declaration ts
    if acc.any (fun prev => prev.name == d.name) then
      reject "duplicate-declaration" d.name d.offset
    declarations (d :: acc) n rest

def parseAll (s : String) : JsProof.Result (List JsProof.Values.Decl) := do
  let ts ← tokenize 0 false [] s.utf8ByteSize (bytes s)
  if ts.isEmpty then reject "empty-module" "expected at least one function"
  declarations [] ts.length ts

end JsProof.Values.Source
