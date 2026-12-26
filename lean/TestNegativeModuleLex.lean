import TestNegativeModuleGrammar

/-!
Closed tokenization for the local Module grammar. Lexical trivia is tracked
at ASI-sensitive boundaries. Quoted names use the same UTF-16 reader as value
proofs. A complete sequence never crosses an unrecognized input byte.
-/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Negative.ModuleErrors

local instance (priority := high) : BEq Char := ⟨fun a b => decide (a = b)⟩
local instance (priority := high) : BEq String := ⟨fun a b => decide (a = b)⟩

inductive Token where
  | word (name : Names.Spelled) (lineBefore : Bool)
  | quoted (text : SymbolName) (lineBefore : Bool)
  | mark (c : Char)
  | digit | arrow | dots | htmlOpen | htmlClose
  | increment (lineBefore : Bool)
  deriving Repr

abbrev Tokens := List Token
abbrev Facts := List Observation

private def readOne (raw : List Char) (c : Char) (cs : List Char) :
    Option (Token × List Char) :=
  match c, cs with
  | '\'', _ | '"', _ => do
    let (s, rest) ← JsProof.Values.Text.quoted c cs
    return (.quoted s (Scopes.lineBreak raw), rest)
  | '<', '!' :: '-' :: '-' :: tail => some (.htmlOpen, tail)
  | '-', '-' :: '>' :: tail => some (.htmlClose, tail)
  | '=', '>' :: tail => some (.arrow, tail)
  | '=', '=' :: _ | '*', '*' :: _ | '*', '=' :: _ | '?', '?' :: _ | '?', '.' :: _ => none
  | '+', '+' :: tail => some (.increment (Scopes.lineBreak raw), tail)
  | '.', '.' :: '.' :: tail => some (.dots, tail)
  | _, _ =>
    if c == '(' || c == ')' || c == '[' || c == ']' || c == '{' || c == '}' ||
        c == ',' || c == ':' || c == ';' || c == '=' || c == '*' || c == '.' ||
        c == '?' || c == '#' then some (.mark c, cs)
    else if '0' ≤ c && c ≤ '9' then
      match cs with
      | n :: _ => if '0' ≤ n && n ≤ '9' then none else some (.digit, cs)
      | [] => some (.digit, cs)
    else do
      let (w, rest) ← Names.readName c cs
      if let next :: _ := rest.rest then guard (next.toNat < 128)
      return (.word w (Scopes.lineBreak raw), rest.rest)

def scan : Nat → List Char → Option Tokens
  | 0, _ => none
  | n + 1, raw =>
    match Header.trim raw with
    | [] => some []
    | c :: rest => do
      let (t, tail) ← readOne raw c rest
      return t :: (← scan n tail)

inductive Scanned : List Char → Tokens → Prop where
  | done : Header.trim raw = [] → Scanned raw []
  | step : Header.trim raw = c :: cs → readOne raw c cs = some (tk, tail) →
      Scanned tail ts → Scanned raw (tk :: ts)

theorem scan_sound {fuel raw ts} (h : scan fuel raw = some ts) : Scanned raw ts := by
  induction fuel generalizing raw ts with
  | zero => cases h
  | succ n ih =>
    unfold scan at h
    cases start : Header.trim raw with
    | nil =>
      rw [start] at h
      cases h
      exact .done start
    | cons c cs =>
      rw [start] at h
      dsimp only at h
      cases item : readOne raw c cs with
      | none => rw [item] at h; cases h
      | some pair =>
        obtain ⟨tk, tail⟩ := pair
        rw [item] at h
        change (do return tk :: (← scan n tail)) = some ts at h
        cases more : scan n tail with
        | none => rw [more] at h; cases h
        | some toks =>
          rw [more] at h
          cases h
          exact .step start item (ih more)

/-- A group is skipped only when the matching parenthesis is present.
    The restricted lexer has no template or regular-expression token. -/
private def closeParen : Nat → Tokens → Option Tokens
  | _, [] => none
  | 0, .mark ')' :: xs => some xs
  | n + 1, .mark ')' :: xs => closeParen n xs
  | n, .mark '(' :: xs => closeParen (n + 1) xs
  | n, _ :: xs => closeParen n xs

def group : Tokens → Option Tokens
  | .mark '(' :: ts => closeParen 0 ts
  | _ => none

def skipKeyword (word : String) (ts : Tokens) : Tokens :=
  match ts with
  | .word w _ :: xs => if w.raw word then xs else ts
  | _ => ts

def skipStar : Tokens → Tokens
  | .mark '*' :: xs => xs
  | ts => ts

def optionalName : Tokens → Tokens
  | .word _ _ :: xs => xs
  | ts => ts

private def functionBody (ts : Tokens) : Option Tokens := do
  let .mark '{' :: body ← group (optionalName (skipStar ts)) | none
  return body

private def methodBody (ts : Tokens) : Option Tokens := do
  let head := skipKeyword "static" ts
  let tail := skipStar (skipKeyword "async" head)
  let .word _ _ :: args := skipKeyword "get" (skipKeyword "set" tail) | none
  let .mark '{' :: body ← group args | none
  return body

private def handler : Tokens → Option Tokens
  | .mark '{' :: .mark '}' :: .word kw _ :: rest => do
    if kw.raw "finally" then
      let .mark '{' :: body := rest | none
      return body
    guard (kw.raw "catch")
    let .mark '{' :: block ← group rest | none
    match block with
    | .mark '}' :: .word fin _ :: .mark '{' :: more =>
      if fin.raw "finally" then some more else none
    | _ => some block
  | .mark '{' :: ts => some ts
  | _ => none

private def atCase : Tokens → Option Tokens
  | .mark '{' :: .word kw _ :: .digit :: .mark ':' :: body =>
    if kw.raw "case" then some body else none
  | .mark '{' :: .word kw _ :: .mark ':' :: body =>
    if kw.raw "default" then some body else none
  | _ => none

/-- All of these positions require a statement or statement-list item.
    A closing brace before a declaration never gets silently discarded. -/
def nested : Tokens → Option (Position × Tokens)
  | .mark '(' :: .mark ')' :: .arrow :: .mark '{' :: xs => some (.arrow, xs)
  | .mark '{' :: .word kw _ :: .digit :: .mark ';' :: xs => do
    guard (kw.raw "void")
    some (.block, xs)
  | .mark '{' :: xs => some (.block, xs)
  | .mark '(' :: .mark '{' :: xs => do return (.method, ← methodBody xs)
  | .word _ _ :: .mark ':' :: xs => some (.labelled, xs)
  | .word kw _ :: xs | .mark '(' :: .word kw _ :: xs => do
    if kw.raw "class" then
      let .mark '{' :: body := optionalName xs | none
      return (.method, ← methodBody body)
    if kw.raw "function" then return (.function, ← functionBody xs)
    if kw.raw "switch" then return (.switchCase, ← atCase (← group xs))
    if kw.raw "do" then return (.loop, xs)
    if kw.raw "for" || kw.raw "while" then return (.loop, ← group xs)
    if kw.raw "try" then return (.handler, ← handler xs)
    guard (kw.raw "if")
    match ← group xs with
    | .mark '{' :: .mark '}' :: .word alt _ :: body =>
      if alt.raw "else" then some (.conditional, body) else none
    | body => some (.conditional, body)
  | _ => none

/-- ImportDeclaration is distinguished from ImportCall and the import.meta
    expression. The actual declaration head is mandatory. -/
def placement (ts : Tokens) : Option Observation := do
  let (position, tokens) ← nested ts
  match tokens with
  | .word kw _ :: .word mod _ :: .word fromKw _ :: .quoted _ _ :: _ => do
    guard (kw.raw "import" && fromKw.raw "from" && !mod.escaped)
    some (.placement position .importing)
  | .word kw _ :: .quoted _ _ :: _ => do
    guard (kw.raw "import")
    some (.placement position .importing)
  | .word kw _ :: .word deflt _ :: _ => do
    guard (kw.raw "export" && deflt.raw "default")
    some (.placement position .exporting)
  | _ => none

end JsProof.Test262.Negative.ModuleErrors
