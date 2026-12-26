import TestNegativeHeader
import TestNegativeParameters

/-!
A bounded, left-anchored lexical window. Any unexamined bytes, including
unsupported tokens, remain an exact suffix of the effective script.
A grammar observation needs its own final delimiter. No evidence is derived
from exhaustion of the window or a tokenization failure.
-/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Negative.Bindings

local instance (priority := high) : BEq Char := ⟨fun a b => decide (a = b)⟩
local instance (priority := high) : BEq String := ⟨fun a b => decide (a = b)⟩

private theorem follow {xs ys zs} (a : Suffix xs ys) (b : Suffix ys zs) : Suffix xs zs := by
  induction a with
  | same => exact b
  | skip _ ih => exact .skip (ih b)

private def thenTail (a : Tail xs) (b : Tail a.rest) : Tail xs :=
  ⟨b.rest, follow a.suffix b.suffix⟩

inductive TokenKind where
  | word (value : Names.Spelled)
  | digit (c : Char)
  | mark (c : Char)
  | arrow | dots | directive
  | hash (adjacent : Bool)
  deriving Repr

abbrev Tokens := List TokenKind

/-- For line-sensitive modifiers, horizontal ASCII whitespace is allowed.
    Skipping an arbitrary comment here could hide an ASI boundary. -/
private def horizontal : List Char → Bool
  | [] => true
  | c :: cs =>
    if c == ' ' || c == '\t' || c.toNat == 11 || c.toNat == 12 then horizontal cs
    else c != '/' && !Header.separator c cs

private def checkName (c : Char) (cs : List Char) : Option (TokenKind × Tail cs) := do
  let (w, tail) ← Names.readName c cs
  if let b :: _ := tail.rest then
    if b.toNat ≥ 128 then return ← none
  if w.raw "async" || w.raw "let" || w.raw "get" || w.raw "set" then
    guard (horizontal tail.rest)
  return (.word w, tail)

private def token (c : Char) (cs : List Char) : Option (TokenKind × Tail cs) :=
  match c, cs with
  | '.', '.' :: '.' :: rest => some (.dots, skip '.' (skip '.' (here rest)))
  | '=', '>' :: rest => some (.arrow, skip '>' (here rest))
  | '=', '=' :: _ | '*', '*' :: _ | '*', '=' :: _ => none
  | '#', rest =>
    let adjacent := match rest with
      | x :: _ => x != '/' && x != ' ' && x != '\t' && x != '\n' && x != '\r' &&
        x.toNat != 11 && x.toNat != 12
      | [] => false
    some (.hash adjacent, here rest)
  | '\'', rest => (Header.consume (bytes "use strict'") rest).map fun tail => (.directive, tail)
  | '"', rest => (Header.consume (bytes "use strict\"") rest).map fun tail => (.directive, tail)
  | ch, rest =>
    if ch == '(' || ch == ')' || ch == '[' || ch == ']' || ch == '{' || ch == '}' ||
        ch == ',' || ch == ':' || ch == ';' || ch == '=' || ch == '*' then
      some (.mark ch, here rest)
    else if '0' ≤ ch && ch ≤ '9' then some (.digit ch, here rest)
    else checkName ch rest

def window : Nat → (cs : List Char) → Tokens × Tail cs
  | 0, cs => ([], here cs)
  | n + 1, cs =>
    let lead := Header.trivia 128 cs
    let more : (xs : List Char) → Tokens × Tail xs := fun xs =>
      match xs with
      | [] => ([], here [])
      | c :: rest =>
        match token c rest with
        | none => ([], here (c :: rest))
        | some (t, next) =>
          let (ts, last) := window n next.rest
          (t :: ts, skip c (thenTail next last))
    let (ts, last) := more lead.rest
    (ts, thenTail lead last)

/-- Only explicit default operands ending at the enclosing delimiter are
    retained. Bare references matter for generator and async parameters. -/
private def initializer : Tokens → Option (Option String × Tokens)
  | .word w :: xs => some (some w.text, xs)
  | .digit _ :: xs => some (none, xs)
  | .mark '[' :: .mark ']' :: xs => some (none, xs)
  | .mark '{' :: .mark '}' :: xs => some (none, xs)
  | .mark '[' :: .digit _ :: .mark ',' :: .digit _ :: .mark ',' ::
    .digit _ :: .mark ']' :: xs => some (none, xs)
  | _ => none

structure Binding where
  target : Target
  names : List String
  rules : List Observation := []
  deriving Repr

/-- Object keys before a colon are deliberately not included in BoundNames. -/
def flatBinding : Tokens → Option (Binding × Tokens)
  | .word x :: xs => some (⟨.identifier, [x.text], []⟩, xs)
  | .mark '[' :: .mark ']' :: xs => some (⟨.array, [], []⟩, xs)
  | .mark '[' :: .word a :: .mark ']' :: xs => some (⟨.array, [a.text], []⟩, xs)
  | .mark '[' :: .word a :: .mark ',' :: .word b :: .mark ']' :: xs =>
    some (⟨.array, [a.text, b.text], []⟩, xs)
  | .mark '{' :: .mark '}' :: xs => some (⟨.object, [], []⟩, xs)
  | .mark '{' :: .word a :: .mark '}' :: xs => some (⟨.object, [a.text], []⟩, xs)
  | .mark '{' :: .word _ :: .mark ':' :: .word a :: .mark '}' :: xs =>
    some (⟨.object, [a.text], []⟩, xs)
  | .mark '{' :: .word a :: .mark ',' :: .word b :: .mark '}' :: xs =>
    some (⟨.object, [a.text, b.text], []⟩, xs)
  | _ => none

private def restBinding (site : Site) (target : Target) (close : Char)
    (xs : Tokens) : Option (Binding × Tokens) := do
  let (item, rest) ← flatBinding xs
  let (after, other, tail) ← match rest with
    | .mark '=' :: operand => do
      let (_, tail) ← initializer operand
      some (Following.initializer, [], tail)
    | .mark ',' :: .word next :: tail => some (.comma, [next.text], tail)
    | .mark ',' :: tail => some (.comma, [], tail)
    | tail => some (.closing, [], tail)
  let .mark last :: more := tail | none
  guard (last == close)
  return (⟨target, item.names ++ other, [.rest site item.target after]⟩, more)

def binding : Tokens → Option (Binding × Tokens)
  | .mark '[' :: .dots :: xs => restBinding .array .array ']' xs
  | .mark '{' :: .dots :: xs => restBinding .object .object '}' xs
  | ts => flatBinding ts

structure Formals where
  parameters : List Parameter := []
  rules : List Observation := []
  operands : List String := []
  deriving Repr

private def oneParameter (rest : Bool) (xs : Tokens) : Option (Formals × Tokens) := do
  let (item, tail) ← binding xs
  let (initialized, refs, remaining) ← match tail with
    | .mark '=' :: operand => do
      let (ref, next) ← initializer operand
      some (true, ref.toList, next)
    | next => some (false, [], next)
  let .mark delimiter :: _ := remaining | none
  guard (delimiter == ',' || delimiter == ')')
  let p ← if rest then some (Parameter.rest item.names)
    else if initialized then some (.initialized item.names)
    else match item.target, item.names with
      | .identifier, [name] => some (.simple name)
      | .identifier, _ => none
      | _, names => some (.pattern names)
  let after := if initialized then Following.initializer
    else if delimiter == ',' then .comma else .closing
  let rules := if rest then Observation.rest .formals item.target after :: item.rules
    else item.rules
  return (⟨[p], rules, refs⟩, remaining)

/-- The opening parenthesis has already been consumed. A result is returned
    only after an actual closing parenthesis. -/
def formals : Nat → Tokens → Option (Formals × Tokens)
  | _, .mark ')' :: ts => some ({}, ts)
  | 0, _ => none
  | n + 1, ts => do
    let (p, rest) ← match ts with
      | .dots :: xs => oneParameter true xs
      | xs => oneParameter false xs
    match rest with
    | .mark ')' :: tail => some (p, tail)
    | .mark ',' :: tail =>
      let (others, last) ← formals n tail
      return (⟨p.parameters ++ others.parameters, p.rules ++ others.rules,
        p.operands ++ others.operands⟩, last)
    | _ => none

end JsProof.Test262.Negative.Bindings
