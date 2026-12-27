import TestNegativeModuleLex

/-!
A closed Script scanner for control-flow contexts. All delimiters are
tokens. Quoted punctuation never changes group depth. A single slash
outside trivia, an HTML comment introducer, hashbang or template stops
the scan. No pattern observation is extracted from an incomplete scan.
-/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Negative.ControlErrors

local instance (priority := high) : BEq Char := ⟨fun a b => decide (a = b)⟩

inductive Op where
  | increment | decrement | plusEq | times | other
  deriving Repr

inductive T where
  | word (w : Names.Spelled) (lineBefore : Bool)
  | number (lineBefore : Bool)
  | quoted (lineBefore : Bool)
  | sign (c : Char)
  | op (kind : Op) (lineBefore : Bool)
  | arrow
  deriving Repr

abbrev Tokens := List T

private def decimal (c : Char) := '0' ≤ c && c ≤ '9'

private def skipDigits : List Char → List Char
  | [] => []
  | c :: rest => if decimal c then skipDigits rest else c :: rest

private def afterNumber (rest : List Char) : List Char :=
  match skipDigits rest with
  | '.' :: d :: tail => if decimal d then skipDigits tail else '.' :: d :: tail
  | xs => xs

private def next (raw : List Char) (c : Char) (rest : List Char) :
    Option (T × List Char) :=
  match c, rest with
  | '\'', _ | '"', _ => do
    let (_, tail) ← JsProof.Values.Text.quoted c rest
    return (.quoted (Scopes.lineBreak raw), tail)
  | '<', '!' :: '-' :: '-' :: _ | '-', '-' :: '>' :: _ | '#', '!' :: _ => none
  | '=', '>' :: xs => some (.arrow, xs)
  | '+', '+' :: xs => some (.op .increment (Scopes.lineBreak raw), xs)
  | '-', '-' :: xs => some (.op .decrement (Scopes.lineBreak raw), xs)
  | '*', xs => some (.op .times (Scopes.lineBreak raw), xs)
  | '+', '=' :: xs => some (.op .plusEq (Scopes.lineBreak raw), xs)
  | '=', '=' :: '=' :: xs | '!', '=' :: '=' :: xs
  | '=', '=' :: xs | '!', '=' :: xs | '<', '=' :: xs | '>', '=' :: xs
  | '<', '<' :: xs | '>', '>' :: xs | '&', '&' :: xs | '|', '|' :: xs =>
    some (.op .other (Scopes.lineBreak raw), xs)
  | _, _ =>
    if c == '(' || c == ')' || c == '{' || c == '}' || c == '[' || c == ']' ||
        c == ';' || c == ',' || c == '=' || c == ':' || c == '.' || c == '#' ||
        c == '?' then some (.sign c, rest)
    else if c == '+' || c == '-' || c == '|' || c == '&' ||
        c == '<' || c == '>' || c == '!' then some (.op .other (Scopes.lineBreak raw), rest)
    else if decimal c then some (.number (Scopes.lineBreak raw), afterNumber rest)
    else do
      let (w, more) ← Names.readName c rest
      if let b :: _ := more.rest then guard (b.toNat < 128)
      return (.word w (Scopes.lineBreak raw), more.rest)

def scan : Nat → List Char → Option Tokens
  | 0, _ => none
  | n + 1, raw =>
    match Header.trim raw with
    | [] => some []
    | c :: cs => do
      let (t, rest) ← next raw c cs
      return t :: (← scan n rest)

inductive Scanned : List Char → Tokens → Prop where
  | done : Header.trim raw = [] → Scanned raw []
  | step : Header.trim raw = c :: cs → next raw c cs = some (t, rest) →
      Scanned rest ts → Scanned raw (t :: ts)

theorem scan_sound {fuel raw ts} (ok : scan fuel raw = some ts) : Scanned raw ts := by
  induction fuel generalizing raw ts with
  | zero => cases ok
  | succ n ih =>
    unfold scan at ok
    cases start : Header.trim raw with
    | nil => rw [start] at ok; cases ok; exact .done start
    | cons c cs =>
      rw [start] at ok
      dsimp only at ok
      cases item : next raw c cs with
      | none => rw [item] at ok; cases ok
      | some pair =>
        obtain ⟨t, rest⟩ := pair
        rw [item] at ok
        change (do return t :: (← scan n rest)) = some ts at ok
        cases more : scan n rest with
        | none => rw [more] at ok; cases ok
        | some toks =>
          rw [more] at ok
          cases ok
          exact .step start item (ih more)

private def throughGroup : Nat → Tokens → Tokens → Option (Tokens × Tokens)
  | _, _, [] => none
  | 0, rev, .sign ')' :: rest => some (rev.reverse, rest)
  | n + 1, rev, .sign ')' :: rest => throughGroup n (.sign ')' :: rev) rest
  | n, rev, .sign '(' :: rest => throughGroup (n + 1) (.sign '(' :: rev) rest
  | n, rev, t :: rest => throughGroup n (t :: rev) rest

def group : Tokens → Option (Tokens × Tokens)
  | .sign '(' :: xs => throughGroup 0 [] xs
  | _ => none

def single : Tokens → Option Tokens
  | .word _ _ :: rest | .number _ :: rest | .quoted _ :: rest => some rest
  | .sign '[' :: .sign ']' :: rest | .sign '{' :: .sign '}' :: rest => some rest
  | .sign '[' :: .number _ :: .sign ',' :: .number _ :: .sign ',' :: .number _ ::
    .sign ',' :: .number _ :: .sign ',' :: .number _ :: .sign ']' :: rest => some rest
  | _ => none

private def binding : Nat → Tokens → Option Tokens
  | 0, _ => none
  | n + 1, .word _ _ :: rest => do
    let tail ← match rest with
      | .sign '=' :: more => single more
      | _ => some rest
    match tail with
    | .sign ';' :: xs => some xs
    | .sign ',' :: xs => binding n xs
    | _ => none
  | _ + 1, _ => none

def simpleStatement : Tokens → Option Tokens
  | .word w _ :: .sign '=' :: tail => do
    guard (!Names.reserved w.text)
    let .sign ';' :: more ← single tail | none
    return more
  | .word _ _ :: .op .increment false :: .sign ';' :: rest
  | .word _ _ :: .op .decrement false :: .sign ';' :: rest => some rest
  | .word kw _ :: rest => do
    guard (kw.raw "var")
    binding 8 rest
  | _ => none

end JsProof.Test262.Negative.ControlErrors
