import TestNegativeUnicodeTables

/-!
Exact local forms of Unicode property escapes and class sets.
The enclosing regular expression must be a complete isolated literal with
valid flags. Unknown tails, additional alternatives, nested sets, operators
with operands, and non-Unicode patterns do not enter the proof.
-/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Negative.UnicodeSets

local instance (priority := high) : BEq Char := ⟨fun a b => decide (a = b)⟩

def digit (c : Char) : Bool := '0' ≤ c && c ≤ '9'

def setSyntax : List Char := ['(', ')', '[', ']', '{', '}', '/', '-', '\\', '|']
def doubled : List Char :=
  ['&', '!', '#', '$', '%', '*', '+', ',', '.', ':', ';', '<', '=', '>', '?',
   '@', '^', '`', '~', '-']

/-- Each restricted witness records an affirmative local grammar observation.
    A doubled hyphen or ampersand by itself lacks the operands for an operator. -/
inductive Claim where
  | property (site : Site) (expression : Property)
  | delimiter (expected : Char) (next : Option Char)
  | countStart (afterBrace : Char)
  | endpoints (leftClass rightClass : Bool)
  | single (c : Char)
  | repeated (c : Char)
  deriving Repr

inductive Reason where
  | property | incomplete | count | range | syntaxChar | doublePunctuator
  deriving Repr

def reason : Claim → Reason
  | .property _ _ => .property
  | .delimiter _ _ => .incomplete
  | .countStart _ => .count
  | .endpoints _ _ => .range
  | .single _ => .syntaxChar
  | .repeated _ => .doublePunctuator

inductive Permitted (_strict : Bool) : Claim → Prop where
  | property : Allowed site p → Permitted _strict (.property site p)
  | delimiter : Permitted _strict (.delimiter expected (some expected))
  | countStart : digit c = true → Permitted _strict (.countStart c)
  | endpoints : Permitted _strict (.endpoints false false)
  | single : c ∉ setSyntax → Permitted _strict (.single c)
  | repeated : c ∉ doubled → Permitted _strict (.repeated c)

private def absent (c : Char) : List Char → Bool
  | [] => true
  | x :: xs => if c = x then false else absent c xs

private theorem absent_iff {c cs} : absent c cs = true ↔ c ∉ cs := by
  induction cs with
  | nil => exact ⟨fun _ h => (nomatch h), fun _ => rfl⟩
  | cons x xs ih =>
    rw [absent]
    by_cases same : c = x
    · cases same
      rw [ite_eq_left rfl]
      exact ⟨fun h => (nomatch h), fun no => False.elim (no (.head _))⟩
    · rw [ite_eq_right same]
      constructor
      · intro ok mem
        cases mem with
        | head => exact same rfl
        | tail _ rest => exact ih.mp ok rest
      · intro no; exact ih.mpr (fun rest => no (.tail _ rest))

def permitted (_strict : Bool) : Claim → Bool
  | .property site p => allowed site p
  | .delimiter c n => decide (n = some c)
  | .countStart c => digit c
  | .endpoints a b => !a && !b
  | .single c => absent c setSyntax
  | .repeated c => absent c doubled

theorem permitted_iff {strict claim} :
    permitted strict claim = true ↔ Permitted strict claim := by
  constructor
  · intro ok
    cases claim with
    | property _ _ => exact .property (allowed_iff.mp ok)
    | delimiter c n =>
      have same : n = some c := of_decide_eq_true ok
      cases same; exact .delimiter
    | countStart _ => exact .countStart ok
    | endpoints a b => cases a <;> cases b <;> first | exact .endpoints | cases ok
    | single _ => exact .single (absent_iff.mp ok)
    | repeated _ => exact .repeated (absent_iff.mp ok)
  · intro ok
    cases ok with
    | property valid => exact allowed_iff.mpr valid
    | delimiter => exact decide_eq_true rfl
    | endpoints => rfl
    | countStart digit => exact digit
    | single absent | repeated absent => exact absent_iff.mpr absent

theorem Permitted.checked {strict claim} (ok : Permitted strict claim) :
    permitted strict claim = true := permitted_iff.mpr ok

theorem Permitted.sloppy {claim} (ok : Permitted true claim) :
    Permitted false claim := permitted_iff.mp ok.checked

private def readName (rev : List Char) : List Char → Property
  | [] => .lone (String.ofList rev.reverse)
  | '=' :: rest => .pair (String.ofList rev.reverse) rest
  | c :: rest => readName (c :: rev) rest

private def closing (rev : List Char) : List Char → Option (List Char × List Char)
  | [] => none
  | '}' :: tail => some (rev.reverse, tail)
  | c :: rest => closing (c :: rev) rest

private def escape (sets complement : Bool) : List Char → Option Claim
  | '\\' :: p :: rest => do
    guard (p == 'p' || p == 'P')
    match rest with
    | '{' :: [] => some (.delimiter '}' none)
    | '{' :: tail => do
      let (raw, []) ← closing [] tail | none
      return .property ⟨sets, p == 'P', complement⟩ (readName [] raw)
    | _ => some (.delimiter '{' rest.head?)
  | _ => none

private def hex (c : Char) : Bool :=
  digit c || ('a' ≤ c && c ≤ 'f') || ('A' ≤ c && c ≤ 'F')

private def scalar : List Char → Option (List Char)
  | '\\' :: 'u' :: a :: b :: c :: d :: tail => if [a,b,c,d].all hex then some tail else none
  | '-' :: tail => some tail
  | c :: tail => if valueChar c then some tail else none
  | [] => none

private def propertyAtom : List Char → Option (List Char)
  | '\\' :: p :: '{' :: more => do
    guard (p == 'p' || p == 'P')
    let (raw, tail) ← closing [] more
    guard (!raw.isEmpty && raw.all valueChar)
    return tail
  | _ => none

private def rangeClaim (raw : List Char) : Option Claim :=
  (do
    let '-' :: rest ← scalar raw | none
    let [] ← propertyAtom rest | none
    return .endpoints false true)
  <|> (do
    let '-' :: rest ← propertyAtom raw | none
    let [] ← scalar rest | none
    return .endpoints true false)

private def punctuator : List Char → Option Claim
  | [c] => some (.single c)
  | [a,b] => if a == b then some (.repeated a) else none
  | ['_',a,b] => if a == b then some (.repeated a) else none
  | _ => none

private def contents (sets complement : Bool) (rev : List Char) : List Char → Option Claim
  | [']'] =>
    let raw := rev.reverse
    escape sets complement raw <|> (if sets then punctuator raw else rangeClaim raw)
  | ']' :: _ => none
  | c :: rest => contents sets complement (c :: rev) rest
  | [] => none

/-- Two backslashes consume each other. A following p or P is a literal and
    its unescaped opening brace must begin a valid quantifier. -/
def observe (sets : Bool) : List Char → Option Claim
  | '\\' :: '\\' :: p :: '{' :: c :: _ =>
    if p == 'p' || p == 'P' then some (.countStart c) else none
  | '[' :: '^' :: rest => contents sets true [] rest
  | '[' :: rest => contents sets false [] rest
  | raw => escape sets false raw

/-- The flat lexer does not traverse nested sets. This exact lexical form
    leaves the inner opening bracket alone between the two class delimiters. -/
def unicodeLiteral : List Char → Option (List Char × List Char)
  | '/' :: '[' :: '[' :: ']' :: '/' :: 'v' :: rest =>
    if Header.ends rest then some (['[','[',']'], ['v']) else none
  | source => do
    let .literal raw flags ← RegExp.literal source | none
    guard (RegExp.flagsOK flags && (flags.any (· == 'u') || flags.any (· == 'v')))
    return (raw, flags)

def recognize (source : List Char) : Option Claim := do
  let (raw, flags) ← unicodeLiteral source
  observe (flags.any (· == 'v')) raw

theorem recognize_sound {source claim} (ok : recognize source = some claim) :
    ∃ raw flags, unicodeLiteral source = some (raw, flags) ∧
      observe (flags.any (· == 'v')) raw = some claim := by
  unfold recognize at ok
  cases seen : unicodeLiteral source with
  | none => rw [seen] at ok; cases ok
  | some pair =>
    obtain ⟨raw, flags⟩ := pair
    rw [seen] at ok
    exact ⟨raw, flags, rfl, ok⟩

end JsProof.Test262.Negative.UnicodeSets
