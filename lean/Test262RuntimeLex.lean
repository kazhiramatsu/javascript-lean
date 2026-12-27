import TestNegativeHeader
import TextValue

/-!
ECMA-262 (2025) §§12.3–12.4, 12.10, B.1.1. Preserve line boundaries
through trivia, including the *inside* of delimited comments. An HTML
close needs a line boundary (or the beginning of a Script). For raw
tests this can be the very first token, before any Test262 metadata.
-/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Runtime

inductive Lexeme where
  | word (name : String)
  | number (n : Nat)
  | tenths (whole digit : Nat)
  | str (s : Values.Text)
  | lp | rp | lb | rb | lc | rc | dot | colon | semi | comma
  | eq | addEq | same | plus | minus | both | star | increment | arrow | bang
  deriving Repr, DecidableEq, Lean.ToExpr

structure Token where
  lexeme : Lexeme
  line : Bool
  deriving Repr, DecidableEq, Lean.ToExpr

abbrev Tokens := List Token
abbrev Input := List Char

namespace Lex

inductive Part where
  | space (line : Bool)
  | symbol (t : Lexeme)

private def span (p : Char → Bool) : Input → Input × Input
  | [] => ([], [])
  | c :: cs =>
    if p c then
      let (word, rest) := span p cs
      (c :: word, rest)
    else ([], c :: cs)

private def single : Input → Input
  | [] => []
  | c :: cs => if Negative.Header.separator c cs then c :: cs else single cs

private def block : Bool → Input → Option (Part × Input)
  | _, [] => none
  | line, '*' :: '/' :: cs => some (.space line, cs)
  | line, c :: cs => block (line || Negative.Header.separator c cs) cs

private def numeric (first : Char) (cs : Input) : Option (Part × Input) := do
  let (rest, tail) := span digit cs
  guard (first != '0' || rest.isEmpty)
  guard (!tail.head?.any idStart)
  let n := (first :: rest).foldl (fun v c => v * 10 + (c.toNat - 48)) 0
  guard (n ≤ 9007199254740991)
  -- The Module fragment permits literals with a single fractional
  -- digit. A separated dot cannot form part of such a literal.
  match tail with
  | '.' :: d :: more =>
    if digit d then
      guard (!more.head?.any idPart)
      return (.symbol (.tenths n (d.toNat - 48)), more)
    -- A contiguous point belongs to the literal. Treating it as
    -- property access would accept an invalid token like 1.name in
    -- a branch that happens not to run. A second dot can begin access.
    guard (!idStart d && d != '\\')
    return (.symbol (.number n), d :: more)
  | ['.'] => return (.symbol (.number n), [])
  | _ => return (.symbol (.number n), tail)

def read (web line : Bool) (c : Char) (cs : Input) : Option (Part × Input) :=
  match c, cs with
  | '/', '/' :: more => some (.space line, single more)
  | '/', '*' :: more => block line more
  | '<', '!' :: '-' :: '-' :: more =>
    if web then some (.space line, single more) else none
  | '-', '-' :: '>' :: more =>
    if web && line then some (.space line, single more) else none
  | '(', _ => some (.symbol .lp, cs)
  | ')', _ => some (.symbol .rp, cs)
  | '[', _ => some (.symbol .lb, cs)
  | ']', _ => some (.symbol .rb, cs)
  | '{', _ => some (.symbol .lc, cs)
  | '}', _ => some (.symbol .rc, cs)
  | '.', '.' :: _ => none
  | '.', _ => some (.symbol .dot, cs)
  | ',', _ => some (.symbol .comma, cs)
  | ';', _ => some (.symbol .semi, cs)
  | ':', _ => some (.symbol .colon, cs)
  | '=', '=' :: '=' :: more => some (.symbol .same, more)
  | '=', '=' :: _ => none
  | '=', '>' :: more => some (.symbol .arrow, more)
  | '!', '=' :: _ => none
  | '!', _ => some (.symbol .bang, cs)
  | '=', _ => some (.symbol .eq, cs)
  | '+', '=' :: more => some (.symbol .addEq, more)
  | '+', '+' :: more => some (.symbol .increment, more)
  | '-', '-' :: _ | '-', '=' :: _ => none
  | '+', _ => some (.symbol .plus, cs)
  | '-', _ => some (.symbol .minus, cs)
  | '&', '&' :: '=' :: _ => none
  | '&', '&' :: more => some (.symbol .both, more)
  | '*', '*' :: _ | '*', '=' :: _ => none
  | '*', _ => some (.symbol .star, cs)
  | q, more => do
    if Negative.Header.separator q more then
      return (.space true, if q.toNat == 226 then more.drop 2 else more)
    if whitespace q || q.toNat == 11 || q.toNat == 12 then return (.space line, more)
    if digit q then return ← numeric q more
    if idStart q then
      let (rest, tail) := span idPart more
      return (.symbol (.word (String.ofList (q :: rest))), tail)
    let (text, tail) ← Values.Text.quoted q more
    return (.symbol (.str text), tail)

def Part.after : Part → Bool
  | .space line => line
  | .symbol _ => false

def Part.emit (line : Bool) (ts : Tokens) : Part → Tokens
  | .space _ => ts
  | .symbol t => ⟨t, line⟩ :: ts

def scan (web : Bool) : Nat → Bool → Input → Option Tokens
  | 0, _, _ => none
  | _+1, _, [] => some []
  | fuel+1, line, c :: cs => do
    let (p, more) ← read web line c cs
    let rest ← scan web fuel p.after more
    return p.emit line rest

inductive Scanned (web : Bool) : Bool → Input → Tokens → Prop where
  | done : Scanned web line [] []
  | next {p : Part} : read web line c cs = some (p, more) →
      Scanned web p.after more ts → Scanned web line (c :: cs) (p.emit line ts)

theorem scan_sound {web fuel line cs ts} (h : scan web fuel line cs = some ts) :
    Scanned web line cs ts := by
  induction fuel generalizing line cs ts with
  | zero => cases h
  | succ fuel ih =>
    cases cs with
    | nil => cases h; exact .done
    | cons c cs =>
      cases step : read web line c cs with
      | none => simp [scan, step] at h
      | some pair =>
        obtain ⟨p, more⟩ := pair
        cases tail : scan web fuel p.after more with
        | none => simp [scan, step, tail] at h
        | some us =>
          simp [scan, step, tail] at h
          subst ts
          exact .next step (ih tail)

theorem Scanned.covered {web line cs ts} (h : Scanned web line cs ts) :
    ∃ fuel, scan web fuel line cs = some ts := by
  induction h with
  | done => exact ⟨1, rfl⟩
  | next step _ ih =>
    obtain ⟨fuel, tail⟩ := ih
    exact ⟨fuel + 1, by simp [scan, step, tail]⟩

theorem Scanned.unique {web line cs ts us} (a : Scanned web line cs ts)
    (b : Scanned web line cs us) : ts = us := by
  induction a generalizing us with
  | done => cases b; rfl
  | next step _ ih =>
    cases b with
    | next step' tail =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (step.symm.trans step'))
      rw [ih tail]

end Lex

-- Only the exact harness directive may precede the original bytes.
-- The line after it starts a fresh line for Annex B.
def input (strict : Bool) (text : String) : Option Input := do
  let raw := Negative.bytes (Negative.effective strict text)
  if strict then Negative.Header.takeText "\"use strict\";\n" raw else some raw

theorem input_eq (strict : Bool) (text : String) : input strict text = some (Negative.bytes text) := by
  cases strict <;> rfl

def tokenize (strict : Bool) (text : String) : Option Tokens := do
  let cs ← input strict text
  Lex.scan true (cs.length + 1) true cs

theorem tokenize_strict (text : String) : tokenize true text = tokenize false text := by
  unfold tokenize
  rw [input_eq, input_eq]

theorem tokenize_sound {strict text ts} (h : tokenize strict text = some ts) :
    Lex.Scanned true true (Negative.bytes text) ts := by
  unfold tokenize at h
  rw [input_eq] at h
  exact Lex.scan_sound (fuel := (Negative.bytes text).length + 1) h

end JsProof.Test262.Runtime
