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

inductive Kind where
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
  deriving Lean.ToExpr

structure Token where
  kind : Kind
  pos : Nat
  line : Bool
  deriving Lean.ToExpr

abbrev Tokens := List Token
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
  let numberTest : Option Test :=
    if receiver != "Number" then none else
      if method = "isNaN" then some .isNaN else
        if method = "isFinite" then some .isFinite else none
  match numberTest, rest with
  | some t, ⟨.rp, _, _⟩ :: tail => return (.leaf (.test t), tail)
  | none, ⟨.comma, _, _⟩ :: rhs =>
    if receiver != "Object" || method != "is" then syntaxError ts "unsupported builtin"
    let some (negative, ⟨.rp, _, _⟩ :: tail) := zero rhs | syntaxError rhs "expected signed zero"
    return (.leaf (.test (if negative then .isNegZero else .isPosZero)), tail)
  | _, _ => syntaxError ts "unsupported builtin or arguments"

private def constant (name : String) : Option Literal :=
  if name = "true" then some (.flag true) else
  if name = "false" then some (.flag false) else
  if name = "undefined" then some .undef else
  if name = "null" then some .null else
  if name = "NaN" then some .nan else
  if name = "Infinity" then some (.infinity false) else none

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
    if name = "Object" ∨ name = "Number" then builtin name arg rest else
      match constant name with
      | some v => .ok (.leaf (.lit v), rest)
      | none => reject "unbound-name" name pos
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
  | ⟨.word name, _, _⟩ :: rest =>
    if name = "null" then some (if strict then .isNull else .isNullish, rest)
    else if strict && name == "undefined" then some (.isUndefined, rest) else none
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

-- Reifying the intermediate tokens lets the kernel check each pass once,
-- without reducing the lexer again at every parser lookahead.
def lexAll (s : String) : Result Tokens :=
  tokenize 0 false [] s.utf8ByteSize (bytes s)

def consumeAll (ts : Tokens) : Result (List Decl) := do
  if ts.isEmpty then reject "empty-module" "expected at least one function"
  declarations [] ts.length ts

def parseAll (s : String) : Result (List Decl) := do
  let ts ← lexAll s
  consumeAll ts

theorem parseAll_of_stages {s ts ds} (a : lexAll s = .ok ts) (b : consumeAll ts = .ok ds) :
    parseAll s = .ok ds := by
  unfold parseAll
  rw [a]
  exact b

end JsProof.Values.Source



/-!
Certificates of complete source consumption for the unary value grammar.
The public relations below record byte intervals and token suffixes. They
do not rely on estimates of parser fuel or assume a successful parse.
-/

set_option backward.match.sparseCases false
set_option maxRecDepth 5000
set_option maxHeartbeats 2000000

namespace JsProof.Values.Source

private theorem bind_ok {a : Result α} {k : α → Result β}
    (h : (a >>= k) = .ok b) : ∃ x, a = .ok x ∧ k x = .ok b := by
  cases a with
  | error _ => contradiction
  | ok x => exact ⟨x, rfl, h⟩

-- A nonempty byte range is attached to every token. Raw words must spell
-- their full identifier. Quoted strings are checked as sequences of UTF-16 units.
def Spelled (kind : Kind) (raw : List Char) : Prop :=
  match kind with
  | .word s => String.ofList raw = s
  | .text units => Text.Valid units ∧ units.length ≤ raw.length
  | _ => True

inductive Lexed : Nat → Bool → List Char → Tokens → Prop where
  | done : Lexed pos line [] []
  | space : whitespace c = true →
      Lexed (pos+1) (line || c == '\n' || c == '\r') cs ts →
      Lexed pos line (c :: cs) ts
  | emit : whitespace c = false → scan pos c cs = .ok (k, last, rest) →
      c :: cs = raw ++ rest → 0 < raw.length → last = pos + raw.length →
      Spelled k raw → Lexed last false rest ts →
      Lexed pos line (c :: cs) (⟨k, pos, line⟩ :: ts)

private theorem word_parts (acc cs : List Char) :
    ∃ taken rest, cs = taken ++ rest ∧ wordEnd acc cs = (acc.reverse ++ taken, rest) := by
  induction cs generalizing acc with
  | nil => exact ⟨[], [], rfl, by rw [wordEnd, List.append_nil]⟩
  | cons c cs ih =>
    cases id : idPart c with
    | false =>
      refine ⟨[], c :: cs, rfl, ?_⟩
      rw [wordEnd, id, List.append_nil]
      rfl
    | true =>
      obtain ⟨xs, tail, src, res⟩ := ih (c :: acc)
      refine ⟨c :: xs, tail, by rw [src]; rfl, ?_⟩
      rw [wordEnd, id, res, List.reverse_cons, List.append_assoc]
      rfl

private theorem numeral_ok {pos chars k} (h : numeral pos chars = .ok k) :
    Spelled k chars := by
  unfold numeral at h
  split at h
  · cases h; trivial
  · split at h <;> cases h
    trivial

private theorem scan_span {pos c cs k last rest}
    (h : scan pos c cs = .ok (k, last, rest)) :
    ∃ raw, c :: cs = raw ++ rest ∧ 0 < raw.length ∧ last = pos + raw.length ∧ Spelled k raw := by
  unfold scan at h
  try dsimp only at h
  split at h
  · obtain ⟨taken, tail, source, result⟩ := word_parts [c] cs
    rw [result] at h
    try dsimp only at h
    split at h
    · obtain ⟨kind, read, step⟩ := bind_ok h
      cases step
      exact ⟨c :: taken, by rw [source]; rfl, Nat.zero_lt_succ _, rfl, numeral_ok read⟩
    · cases h
      exact ⟨c :: taken, by rw [source]; rfl, Nat.zero_lt_succ _, rfl, rfl⟩
  try dsimp only at h
  split at h
  · split at h
    · rename_i units tail quoted
      cases h
      obtain ⟨raw, input, sizeBound⟩ := Text.quoted_source quoted
      have eq : cs = (raw ++ [c]) ++ rest := by simpa [List.append_assoc] using input
      refine ⟨c :: (raw ++ [c]), by rw [eq]; rfl, Nat.zero_lt_succ _, ?_,
        Text.quoted_valid quoted, ?_⟩
      · have size : cs.length - rest.length = (raw ++ [c]).length :=
          Nat.sub_eq_of_eq_add (by rw [eq]; exact List.length_append)
        rw [size, Nat.add_assoc, Nat.one_add]
        rfl
      · rw [List.length_cons, List.length_append]
        exact Nat.le_trans sizeBound (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_succ _))
    · contradiction
  try dsimp only at h
  split at h
  all_goals first
    | contradiction
    | (cases h; exact ⟨[_, _, _], rfl, Nat.zero_lt_succ _, rfl, trivial⟩)
    | (cases h; exact ⟨[_, _], rfl, Nat.zero_lt_succ _, rfl, trivial⟩)
    | (split at h <;> first
        | contradiction
        | (cases h; exact ⟨[_, _], rfl, Nat.zero_lt_succ _, rfl, trivial⟩)
        | (cases h; exact ⟨[_], rfl, Nat.zero_lt_succ _, rfl, trivial⟩))

private theorem tokenize_all {n pos line acc cs ts}
    (h : tokenize pos line acc n cs = .ok ts) :
    ∃ rest, ts = acc.reverse ++ rest ∧ Lexed pos line cs rest := by
  induction n generalizing pos line acc cs with
  | zero =>
    cases cs <;> cases h
    exact ⟨[], by simp, .done⟩
  | succ n ih =>
    cases cs with
    | nil =>
      cases h
      exact ⟨[], by simp, .done⟩
    | cons c cs =>
      rw [tokenize] at h
      split at h
      · rename_i blank
        obtain ⟨rest, eq, consumed⟩ := ih h
        exact ⟨rest, eq, .space blank consumed⟩
      · rename_i notBlank
        obtain ⟨⟨kind, last, tail⟩, scanned, next⟩ := bind_ok h
        obtain ⟨raw, bytesRead, positive, offset, spelled⟩ := scan_span scanned
        obtain ⟨rest, eq, consumed⟩ := ih next
        refine ⟨⟨kind, pos, line⟩ :: rest, ?_, .emit (Bool.eq_false_iff.mpr notBlank)
          scanned bytesRead positive offset spelled consumed⟩
        simpa [List.append_assoc] using eq


def Located (input : List Char) (pos : Nat) (t : Token) : Prop :=
  ∃ pre raw post, input = pre ++ (raw ++ post) ∧ t.pos = pos + pre.length ∧
    0 < raw.length ∧ Spelled t.kind raw

private theorem Located.shift {input pos t} (before : List Char)
    (loc : Located input (pos + before.length) t) : Located (before ++ input) pos t := by
  obtain ⟨pre, raw, post, src, offset, more⟩ := loc
  refine ⟨before ++ pre, raw, post, ?_, ?_, more⟩
  · rw [src, List.append_assoc]
  · rw [offset, List.length_append, Nat.add_assoc]

theorem Lexed.located {pos line input ts} (h : Lexed pos line input ts) :
    ∀ t ∈ ts, Located input pos t := by
  induction h with
  | done => intro _ absent; cases absent
  | @space c pos line cs ts _ _ ih =>
    intro t mem
    exact Located.shift [c] (ih t mem)
  | @emit c pos cs kind last rest raw ts line _ _ read positive offset spelled _ ih =>
    intro t mem
    rcases List.mem_cons.mp mem with head | tail
    · subst t
      exact ⟨[], raw, rest, read, rfl, positive, spelled⟩
    · rw [read]
      apply Located.shift raw
      rw [← offset]
      exact ih t tail

theorem Lexed.ordered {pos line input ts} (h : Lexed pos line input ts) :
    ts.Pairwise (fun x y => x.pos < y.pos) := by
  induction h with
  | done => exact .nil
  | space _ _ ih => exact ih
  | emit _ _ _ positive offset _ consumed ih =>
    refine List.pairwise_cons.mpr ⟨?_, ih⟩
    intro t mem
    obtain ⟨pre, _, _, _, pos, _⟩ := consumed.located t mem
    rw [pos, offset]
    exact Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right positive) (Nat.le_add_right _ _)

-- Remainder relates a token list to a suffix reachable by dropping whole
-- tokens, without creating tokens or extending the input.
inductive Remainder : Tokens → Tokens → Prop where
  | same : Remainder ts ts
  | drop : Remainder ts rest → Remainder (t :: ts) rest

theorem Remainder.trans {a b c} (x : Remainder a b) (y : Remainder b c) :
    Remainder a c := by
  induction x with
  | same => exact y
  | drop _ ih => exact .drop (ih y)

theorem Remainder.mem {a b} (x : Remainder a b) {t} (h : t ∈ b) : t ∈ a := by
  induction x with
  | same => exact h
  | drop _ ih => exact .tail _ (ih h)

theorem Remainder.sorted {a b} (x : Remainder a b)
    (sorted : a.Pairwise (fun x y => x.pos < y.pos)) :
    b.Pairwise (fun x y => x.pos < y.pos) := by
  induction x with
  | same => exact sorted
  | drop _ ih => exact ih (List.pairwise_cons.mp sorted).2

theorem Remainder.split {a b} (x : Remainder a b) : ∃ pre, a = pre ++ b := by
  induction x with
  | same => exact ⟨[], rfl⟩
  | drop _ ih =>
    obtain ⟨pre, eq⟩ := ih
    exact ⟨_ :: pre, by rw [eq]; rfl⟩

-- Each output text literal inherits every predicate proved for the
-- corresponding input tokens. The index bound is unconditional.
def BoundedWith (p : Text → Prop) : E → Prop
  | .leaf (.unit _ i) | .leaf (.longer i) => i < 8
  | .leaf (.lit (.text units)) => p units
  | .leaf _ => True
  | .neg e => BoundedWith p e
  | .bin _ x y => BoundedWith p x ∧ BoundedWith p y
  | .cond c x y => BoundedWith p c ∧ BoundedWith p x ∧ BoundedWith p y

def Bounded := BoundedWith (fun _ => True)

private def TokenTexts (p : Text → Prop) (ts : Tokens) : Prop :=
  ∀ units pos line, (⟨.text units, pos, line⟩ : Token) ∈ ts → p units

private def Checked (ts : Tokens) (e : E) :=
  ∀ p, TokenTexts p ts → BoundedWith p e

private theorem Checked.weaken {pre ts e} (h : Checked ts e) (r : Remainder pre ts) :
    Checked pre e := fun p all => h p (fun _ _ _ mem => all _ _ _ (r.mem mem))

private theorem Checked.bounded {ts e} (h : Checked ts e) : Bounded e :=
  h _ (fun _ _ _ _ => trivial)

private def Reads (input : Tokens) (value : E) (tail : Tokens) : Prop :=
  Remainder input tail ∧ Checked input value

private theorem constant_literal {name v ts} (h : constant name = some v) :
    Checked ts (.leaf (.lit v)) := by
  unfold constant at h
  repeat' first | contradiction | (cases h; intro _ _; trivial) | split at h

private def Sound (read : Parse) : Prop :=
  ∀ {ts e tail}, read ts = .ok (e, tail) → Reads ts e tail

private theorem zero_tail {ts n tail} (h : zero ts = some (n, tail)) : Remainder ts tail := by
  unfold zero at h
  split at h <;> cases h
  · exact .drop .same
  · exact .drop (.drop .same)

private theorem access_sound : Sound access := by
  intro ts e tail h
  unfold access at h
  split at h
  · cases h; exact ⟨.drop (.drop .same), fun _ _ => trivial⟩
  · cases h; exact ⟨.drop (.drop .same), fun _ _ => trivial⟩
  · unfold bounded at h
    split at h <;> cases h
    exact ⟨.drop (.drop (.drop .same)), fun _ _ => by assumption⟩
  · unfold bounded at h
    split at h <;> cases h
    exact ⟨.drop (.drop (.drop (.drop .same))), fun _ _ => by assumption⟩
  · cases h; exact ⟨.same, fun _ _ => trivial⟩

private theorem builtin_sound {receiver arg} : Sound (builtin receiver arg) := by
  intro ts e tail h
  unfold builtin at h
  split at h <;> try contradiction
  try dsimp only at h
  split at h <;> try contradiction
  try dsimp only at h
  split at h
  · cases h; exact ⟨.drop (.drop (.drop (.drop (.drop .same)))), fun _ _ => trivial⟩
  · try dsimp only at h
    split at h <;> try contradiction
    try dsimp only at h
    split at h <;> try contradiction
    rename_i sign pos line rest eq
    cases h
    exact ⟨.drop (.drop (.drop (.drop (.drop ((zero_tail eq).trans (.drop .same)))))), fun _ _ => trivial⟩
  · contradiction

private theorem primary_sound {arg nested} (ok : Sound nested) : Sound (primary arg nested) := by
  intro ts e tail h
  unfold primary at h
  split at h
  · obtain ⟨⟨body, rest⟩, nestedRead, result⟩ := bind_ok h
    obtain ⟨consumed, valid⟩ := ok nestedRead
    try dsimp only at result
    split at result <;> try contradiction
    rename_i equation
    cases equation
    cases result
    exact ⟨.drop (consumed.trans (.drop .same)), valid.weaken (.drop .same)⟩
  · cases h; exact ⟨.drop .same, fun _ all => all _ _ _ (.head _)⟩
  · cases h; exact ⟨.drop .same, fun _ _ => trivial⟩
  · cases h; exact ⟨.drop (.drop .same), fun _ _ => trivial⟩
  · cases h; exact ⟨.drop .same, fun _ _ => trivial⟩
  · cases h; exact ⟨.drop (.drop .same), fun _ _ => trivial⟩
  · cases h; exact ⟨.drop (.drop .same), fun _ _ => trivial⟩
  · split at h
    · exact ⟨.drop (access_sound h).1, (access_sound h).2.weaken (.drop .same)⟩
    · split at h
      · exact ⟨.drop (builtin_sound h).1, (builtin_sound h).2.weaken (.drop .same)⟩
      · split at h <;> cases h
        exact ⟨.drop .same, constant_literal (by assumption)⟩
  · contradiction

private theorem unary_sound {arg nested n} (ok : Sound nested) : Sound (unary arg nested n) := by
  induction n with
  | zero => intro _ _ _ h; contradiction
  | succ n ih =>
    intro ts e tail h
    rw [unary] at h
    dsimp only at h
    split at h
    · obtain ⟨⟨value, rest⟩, read, result⟩ := bind_ok h
      cases result
      exact ⟨.drop (ih read).1, (ih read).2.weaken (.drop .same)⟩
    · exact primary_sound ok h

private theorem comparison_tail {ts strict t tail}
    (h : comparison strict ts = some (t, tail)) : Remainder ts tail := by
  unfold comparison at h
  split at h
  · split at h
    · cases h; exact .drop .same
    · split at h <;> cases h
      exact .drop .same
  · split at h <;> try contradiction
    cases eq : zero ts with
    | none => rw [eq] at h; contradiction
    | some z =>
      rcases z with ⟨neg, rest'⟩
      rw [eq] at h
      cases h
      exact zero_tail eq

private theorem test_sound {arg nested} (ok : Sound nested) : Sound (test arg nested) := by
  intro ts e tail h
  unfold test at h
  obtain ⟨⟨left, rest⟩, read, step⟩ := bind_ok h
  obtain ⟨consumed, valid⟩ := unary_sound ok read
  try dsimp only at step
  split at step
  · split at step <;> try contradiction
    rename_i t rest' eq
    cases step
    refine ⟨consumed.trans (.drop (comparison_tail eq)), ?_⟩
    split <;> intro _ _ <;> trivial
  · unfold bounded at step
    split at step <;> cases step
    exact ⟨consumed.trans (.drop (.drop .same)), fun _ _ => by assumption⟩
  · cases step
    exact ⟨consumed, valid⟩


private theorem more_sound {op operand n e ts origin value tail} (ok : Sound operand)
    (first : Reads origin e ts) (h : more op operand n e ts = .ok (value, tail)) :
    Reads origin value tail := by
  induction n generalizing ts e with
  | zero => contradiction
  | succ n ih =>
    rw [more] at h
    dsimp only at h
    split at h
    · split at h
      · obtain ⟨⟨rhs, rest⟩, read, next⟩ := bind_ok h
        have right := ok read
        exact ih (e := .bin op e rhs) ⟨first.1.trans (.drop right.1),
          fun p all => ⟨first.2 p all, right.2.weaken (first.1.trans (.drop .same)) p all⟩⟩ next
      · cases h; exact first
    · cases h; exact first

private theorem conjunction_sound {operand} (ok : Sound operand) :
    Sound (conjunction operand) := by
  intro ts e tail h
  unfold conjunction at h
  obtain ⟨⟨left, rest⟩, read, step⟩ := bind_ok h
  exact more_sound ok (ok read) step

private theorem logical_sound {operand} (ok : Sound operand) : Sound (logical operand) := by
  intro ts e tail h
  unfold logical at h
  obtain ⟨⟨left, rest⟩, read, step⟩ := bind_ok h
  have first := ok read
  try dsimp only at step
  split at step
  · obtain ⟨⟨result, after⟩, readResult, last⟩ := bind_ok step
    have good := more_sound ok first readResult
    try dsimp only at last
    split at last <;> try contradiction
    cases last; exact good
  · obtain ⟨⟨lhs, rest'⟩, readLeft, readMore⟩ := bind_ok step
    obtain ⟨⟨result, after⟩, readRight, last⟩ := bind_ok readMore
    have good := more_sound (conjunction_sound ok) (more_sound ok first readLeft) readRight
    try dsimp only at last
    split at last <;> try contradiction
    cases last; exact good

private theorem expression_sound {arg n} : Sound (expression arg n) := by
  induction n with
  | zero => intro _ _ _ h; contradiction
  | succ n ih =>
    intro ts e tail h
    rw [expression] at h
    dsimp only at h
    obtain ⟨⟨cond, rest⟩, read, step⟩ := bind_ok h
    have first := logical_sound (test_sound ih) read
    try dsimp only at step
    split at step
    · obtain ⟨⟨yes, after⟩, left, step'⟩ := bind_ok step
      have goodLeft := ih left
      try dsimp only at step'
      split at step' <;> try contradiction
      rename_i equation
      cases equation
      obtain ⟨⟨no, final⟩, right, finish⟩ := bind_ok step'
      have goodRight := ih right
      cases finish
      exact ⟨first.1.trans (.drop (goodLeft.1.trans (.drop goodRight.1))),
        fun p all => ⟨first.2 p all, goodLeft.2.weaken (first.1.trans (.drop .same)) p all,
          goodRight.2.weaken (first.1.trans (.drop (goodLeft.1.trans (.drop .same)))) p all⟩⟩
    · cases step; exact first


def Keyword (d : Decl) : String := if d.exported then "export" else "function"

def Header (d : Decl) : List Kind :=
  (if d.exported then [.word "export"] else []) ++
    [.word "function", .word d.name, .lp, .word d.param, .rp, .lc]

def CompleteBody (d : Decl) (input tail : Tokens) : Prop :=
  ∃ (before : Tokens) (pos : Nat) (line : Bool) (start : Token) (rest : Tokens)
      (semiAt endAt : Nat) (semiLine endLine : Bool),
    input = before ++ ⟨.word "return", pos, line⟩ :: start :: rest ∧
    before.map Token.kind = Header d ∧ start.line = false ∧
    expression d.param (rest.length + 2) (start :: rest) =
      .ok (d.body, ⟨.semi, semiAt, semiLine⟩ :: ⟨.rc, endAt, endLine⟩ :: tail)

structure Piece (first : Token) (rest : Tokens) (d : Decl) (tail : Tokens) : Prop where
  offset : d.offset = first.pos
  keyword : first.kind = .word (Keyword d)
  names : binding d.name = true ∧ binding d.param = true ∧ d.param ≠ d.name
  ranges : Bounded d.body
  shorter : Remainder rest tail
  body : CompleteBody d (first :: rest) tail

private theorem declaration_sound {ts d tail} (h : declaration ts = .ok (d, tail)) :
    ∃ first rest, ts = first :: rest ∧ Piece first rest d tail := by
  unfold declaration at h
  split at h <;> try contradiction
  rename_i first more
  try dsimp only at h
  split at h <;> try contradiction
  rename_i fnPos fnLine name nameAt nameLine lpAt lpLine arg argAt argLine
    rpAt rpLine lcAt lcLine retAt retLine start rest choose
  try dsimp only at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  rename_i nameOk argOk noLine
  have safeName : binding name = true := by simpa using nameOk
  have safeArg : binding arg = true ∧ arg ≠ name := by simpa [BEq.beq] using argOk
  have sameLine : start.line = false := Bool.eq_false_iff.mpr noLine
  obtain ⟨⟨body, remaining⟩, read, result⟩ := bind_ok h
  try dsimp only at result
  split at result <;> try contradiction
  cases result
  have good := expression_sound read
  have suffix := good.1.trans (.drop (.drop .same))
  refine ⟨first, more, rfl, ?_⟩
  split at choose
  · rename_i eq
    cases eq
    cases choose
    refine ⟨rfl, rfl, ⟨safeName, safeArg⟩, good.2.bounded, ?_, ?_⟩
    · exact .drop (.drop (.drop (.drop (.drop (.drop (.drop suffix))))))
    · exact ⟨[_, _, _, _, _, _, _], _, _, _, _, _, _, _, _, rfl, rfl, sameLine, read⟩
  · cases choose
    refine ⟨rfl, rfl, ⟨safeName, safeArg⟩, good.2.bounded, ?_, ?_⟩
    · exact .drop (.drop (.drop (.drop (.drop (.drop suffix)))))
    · exact ⟨[_, _, _, _, _, _], _, _, _, _, _, _, _, _, rfl, rfl, sameLine, read⟩


-- The only terminal case is the empty token list. Each step consumes an
-- entire declaration, including its semicolon and closing brace.
inductive Parsed : Tokens → List Decl → Prop where
  | done : Parsed [] []
  | step : Piece first rest d tail → d.name ∉ ds.map Decl.name →
      Parsed tail ds → Parsed (first :: rest) (d :: ds)

private def DisjointNames (xs ys : List Decl) : Prop :=
  ∀ d ∈ xs, d.name ∉ ys.map Decl.name

private theorem fresh {ds : List Decl} {name : String}
    (h : ¬ ds.any (fun d => d.name == name) = true) : ∀ d ∈ ds, d.name ≠ name := by
  induction ds with
  | nil => intro _ absent; cases absent
  | cons x xs ih =>
    intro d mem
    rcases List.mem_cons.mp mem with eq | mem'
    · subst d
      intro same
      apply h
      simp [List.any_cons, BEq.beq, same]
    · apply ih _ d mem'
      intro found
      exact h (by rw [List.any_cons, found, Bool.or_true])

private theorem declarations_sound {acc n ts output}
    (h : declarations acc n ts = .ok output) :
    ∃ ds, output = acc.reverse ++ ds ∧ Parsed ts ds ∧ DisjointNames acc ds := by
  induction n generalizing acc ts with
  | zero =>
    cases ts <;> cases h
    exact ⟨[], by simp, .done, fun _ _ absent => by cases absent⟩
  | succ n ih =>
    cases ts with
    | nil =>
      cases h
      exact ⟨[], by simp, .done, fun _ _ absent => by cases absent⟩
    | cons t rest =>
      rw [declarations] at h <;> try exact fun bad => by cases bad
      obtain ⟨⟨d, tail⟩, read, next⟩ := bind_ok h
      obtain ⟨first, remaining, pair, piece⟩ := declaration_sound read
      cases pair
      try dsimp only at next
      split at next <;> try contradiction
      rename_i distinct
      obtain ⟨ds, result, complete, apart⟩ := ih next
      refine ⟨d :: ds, ?_, .step piece (apart d (.head _)) complete, ?_⟩
      · simpa [List.append_assoc] using result
      · intro decl mem duplicate
        rcases List.mem_cons.mp duplicate with here | later
        · exact fresh distinct decl mem here
        · exact apart decl (.tail _ mem) later

theorem Parsed.unique {ts ds} (parsed : Parsed ts ds) : (ds.map Decl.name).Nodup := by
  induction parsed with
  | done => exact .nil
  | step _ fresh _ ih => exact List.nodup_cons.mpr ⟨fresh, ih⟩

theorem Parsed.part {ts ds} (parsed : Parsed ts ds) {d} (mem : d ∈ ds) :
    ∃ first rest tail, Remainder ts (first :: rest) ∧ Piece first rest d tail := by
  induction parsed with
  | done => cases mem
  | step found _ _ ih =>
    rcases List.mem_cons.mp mem with head | later
    · subst d; exact ⟨_, _, _, .same, found⟩
    · obtain ⟨first, rest, tail, suffix, piece⟩ := ih later
      exact ⟨first, rest, tail, .drop (found.shorter.trans suffix), piece⟩

theorem Parsed.order {ts ds} (parsed : Parsed ts ds)
    (sorted : ts.Pairwise (fun x y => x.pos < y.pos)) :
    ds.Pairwise (fun x y => x.offset < y.offset) := by
  induction parsed with
  | done => exact .nil
  | step p _ tail ih =>
    have rest := List.pairwise_cons.mp sorted
    refine List.pairwise_cons.mpr ⟨?_, ih (p.shorter.sorted rest.2)⟩
    intro d mem
    obtain ⟨t, _, _, suffix, piece⟩ := tail.part mem
    rw [p.offset, piece.offset]
    exact rest.1 t (p.shorter.mem (suffix.mem (.head _)))


/-- An offset is the byte length of the prefix preceding the first word
    of this declaration, not a count of characters or UTF-16 code units. -/
def Anchored (s : String) (d : Decl) : Prop :=
  ∃ before key after, bytes s = before ++ (key ++ after) ∧ d.offset = before.length ∧
    0 < key.length ∧ String.ofList key = Keyword d

theorem Anchored.inBounds {s d} (anchor : Anchored s d) : d.offset < s.utf8ByteSize := by
  obtain ⟨pre, word, post, src, offset, positive, _⟩ := anchor
  have len : (bytes s).length = s.utf8ByteSize := by
    unfold bytes
    rw [List.length_map]
    rfl
  rw [← len, offset, src, List.length_append, List.length_append]
  exact Nat.lt_add_of_pos_right (Nat.lt_of_lt_of_le positive (Nat.le_add_right _ _))

theorem Parsed.anchor {s ds ts} (parsed : Parsed ts ds) (lexed : Lexed 0 false (bytes s) ts)
    {d} (mem : d ∈ ds) : Anchored s d := by
  obtain ⟨first, _, _, suffix, piece⟩ := parsed.part mem
  obtain ⟨pre, raw, post, src, pos, positive, word⟩ :=
    lexed.located first (suffix.mem (.head _))
  rw [piece.keyword] at word
  exact ⟨pre, raw, post, src, piece.offset.trans (pos.trans (Nat.zero_add _)), positive, word⟩

structure FileFacts (s : String) (ds : List Decl) : Prop where
  complete : ∃ ts, Lexed 0 false (bytes s) ts ∧ Parsed ts ds
  nonempty : ds ≠ []
  unique : (ds.map Decl.name).Nodup
  ordered : ds.Pairwise (fun x y => x.offset < y.offset)
  anchored : ∀ d ∈ ds, Anchored s d
  bindings : ∀ d ∈ ds, binding d.name = true ∧ binding d.param = true ∧ d.param ≠ d.name
  bounded : ∀ d ∈ ds, Bounded d.body

/-- On success there is no unprocessed byte suffix or token suffix. The
    declaration order is strictly increasing by offset and names are unique.
    Every parsed expression has only indices in the closed interval 0..7. -/
theorem parseAll_sound {s ds} (h : parseAll s = .ok ds) : FileFacts s ds := by
  unfold parseAll at h
  obtain ⟨ts, tokens, next⟩ := bind_ok h
  change consumeAll ts = .ok ds at next
  unfold consumeAll at next
  split at next <;> try contradiction
  rename_i nonempty
  obtain ⟨rest, eq, lexed⟩ := tokenize_all tokens
  change ts = rest at eq
  subst rest
  obtain ⟨decls, eq, parsed, _⟩ := declarations_sound next
  change ds = decls at eq
  subst decls
  refine ⟨⟨ts, lexed, parsed⟩, ?_, parsed.unique, parsed.order lexed.ordered,
    fun _ mem => parsed.anchor lexed mem, ?_, ?_⟩
  · intro empty
    subst ds
    cases parsed
    exact nonempty rfl
  · intro d mem
    obtain ⟨_, _, _, _, piece⟩ := parsed.part mem
    exact piece.names
  · intro d mem
    obtain ⟨_, _, _, _, piece⟩ := parsed.part mem
    exact piece.ranges

private theorem Remainder.append (front rest : Tokens) : Remainder (front ++ rest) rest := by
  induction front with
  | nil => exact .same
  | cons _ _ ih => exact .drop ih

private theorem CompleteBody.checked {d ts tail} (h : CompleteBody d ts tail) :
    Checked ts d.body := by
  obtain ⟨front, _, _, _, _, _, _, _, _, source, _, _, read⟩ := h
  subst ts
  exact (expression_sound read).2.weaken ((Remainder.append front _).trans (.drop .same))

/-- Every text literal has valid UTF-16 units and cannot be longer than
    the original source in bytes. No upper bound on the file is assumed. -/
theorem FileFacts.literals {s ds} (f : FileFacts s ds) {d} (mem : d ∈ ds) :
    BoundedWith (fun u => Text.Valid u ∧ u.length ≤ s.utf8ByteSize) d.body := by
  obtain ⟨ts, lexed, parsed⟩ := f.complete
  obtain ⟨first, tail, _, suffix, piece⟩ := parsed.part mem
  apply piece.body.checked.weaken suffix
  intro units pos line token
  obtain ⟨pre, raw, post, complete, _, _, spelled⟩ :=
    lexed.located (⟨.text units, pos, line⟩ : Token) token
  change Text.Valid units ∧ units.length ≤ raw.length at spelled
  have len : (bytes s).length = s.utf8ByteSize := by
    unfold bytes
    rw [List.length_map]
    rfl
  refine ⟨spelled.1, Nat.le_trans spelled.2 ?_⟩
  rw [← len, complete, List.length_append, List.length_append]
  exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_left _ _)

end JsProof.Values.Source
