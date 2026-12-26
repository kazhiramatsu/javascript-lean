import TestNegativeHeader

/-!
Local escape, delimiter and strict-prologue violations from ECMA-262 (2025)
§§11.2.1–2, 12.9.4, 12.9.6 and 13.2.8.1. Template evidence is restricted
to a stand-alone untagged template. A malformed cooked escape can be legal
in a tagged template and is never used as evidence in that context.
-/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Negative.Strings

local instance (priority := high) : BEq Char := ⟨fun a b => decide (a = b)⟩
local instance (priority := high) : BEq String := ⟨fun a b => decide (a = b)⟩

private def digit (c : Char) : Bool := '0' ≤ c && c ≤ '9'
private def letter (c : Char) : Bool :=
  ('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z')

def nibble (c : Char) : Option Nat :=
  if digit c then some (c.toNat - 48)
  else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 87)
  else if 'A' ≤ c && c ≤ 'F' then some (c.toNat - 55)
  else none

def decode (acc : Nat) : List Char → Option Nat
  | [] => some acc
  | c :: cs => (nibble c).bind fun n => decode (acc * 16 + n) cs

inductive HexValue : Nat → List Char → Nat → Prop where
  | done : HexValue n [] n
  | step : nibble c = some d → HexValue (n * 16 + d) cs v → HexValue n (c :: cs) v

theorem decode_iff {acc cs value} :
    decode acc cs = some value ↔ HexValue acc cs value := by
  constructor
  · intro h
    induction cs generalizing acc with
    | nil => cases h; exact .done
    | cons c cs ih =>
      cases d : nibble c with
      | none => rw [decode, d] at h; cases h
      | some x =>
        rw [decode, d] at h
        exact .step d (ih h)
  · intro h
    induction h with
    | done => rfl
    | step d _ ih => rw [decode, d]; exact ih

inductive Context where
  | quoted | strictPrologue | untagged
  deriving Repr

inductive Feature where
  | numericEscape
  | fixed (width : Nat) (text : List Char)
  | braced (digits : List Char) (closed : Bool)
  | rawLine | unterminated
  deriving Repr

structure Claim where
  context : Context
  feature : Feature
  deriving Repr

/-- A Use Strict Directive later in a Directive Prologue applies throughout
    the body, including to earlier directives containing legacy escapes. -/
inductive Permitted (strict : Bool) : Claim → Prop where
  | numeric : strict = false → Permitted strict ⟨.quoted, .numericEscape⟩
  | fixed : width ≤ ds.length → HexValue 0 (ds.take width) value →
      Permitted strict ⟨ctx, .fixed width ds⟩
  | braced : ds ≠ [] → HexValue 0 ds value → value ≤ 0x10ffff →
      Permitted strict ⟨ctx, .braced ds true⟩

def permitted (strict : Bool) : Claim → Bool
  | ⟨.quoted, .numericEscape⟩ => !strict
  | ⟨_, .fixed width ds⟩ => width ≤ ds.length && (decode 0 (ds.take width)).isSome
  | ⟨_, .braced ds true⟩ =>
    !ds.isEmpty && (decode 0 ds).any (fun n => n ≤ 0x10ffff)
  | _ => false

theorem Permitted.checked {strict claim} (ok : Permitted strict claim) :
    permitted strict claim = true := by
  cases ok with
  | numeric e => cases e; rfl
  | fixed length h =>
    rw [permitted, decide_eq_true length, decode_iff.mpr h]
    rfl
  | @braced ds value _ ne h bound =>
    have nonempty : ds.isEmpty = false := by cases ds with
      | nil => exact False.elim (ne rfl)
      | cons => rfl
    rw [permitted, nonempty, decode_iff.mpr h]
    exact decide_eq_true bound

theorem Permitted.sloppy {claim} (ok : Permitted true claim) : Permitted false claim := by
  cases ok with
  | numeric => exact .numeric rfl
  | fixed len h => exact .fixed len h
  | braced ne h b => exact .braced ne h b

/-! ### Positive spelling of a complete isolated candidate -/

private def quote (c : Char) := c == '"' || c == '\''
private def template (c : Char) := c.toNat == 96

private def letters : List Char → List Char
  | [] => []
  | c :: cs => if letter c then letters cs else c :: cs

/-- One simple substitution between a template head and its tail. -/
private def substitution : List Char → Option (List Char)
  | '{' :: q :: rest => do
    if !quote q then none
    else
      let r :: '}' :: tail ← some (letters rest) | none
      if r != q then none
      else
        let close :: final ← some (letters tail) | none
        if template close then some final else none
  | _ => none

/-- Only plain ASCII suffixes are admitted after the candidate escape.
    Outside this fragment, the recognizer returns no witness. -/
private def segment (q : Char) : List Char → Option (List Char × List Char)
  | [] => none
  | c :: cs =>
    if c == q then some ([], cs)
    else if template q && c == '$' then (substitution cs).map fun tail => ([], tail)
    else if digit c || letter c || c == '{' || c == '}' || c == '_' then
      (segment q cs).map fun (more, tail) => (c :: more, tail)
    else none

private def brace : List Char → List Char × Bool
  | [] => ([], false)
  | '}' :: _ => ([], true)
  | c :: cs =>
    let (digits, closed) := brace cs
    (c :: digits, closed)

private def classify (c : Char) (cs : List Char) : Option Feature :=
  if c == 'x' then some (.fixed 2 cs)
  else if c == 'u' then
    match cs with
    | '{' :: rest =>
      let (ds, closed) := brace rest
      some (.braced ds closed)
    | _ => some (.fixed 4 cs)
  else if digit c && (c != '0' || cs.head?.any digit) then some .numericEscape
  else none

private def afterLine (q : Char) : List Char → Bool
  | [] => true
  | c :: rest => c == q && Header.ends rest

/-- Raw LF/CR violate the ordinary quote rule. This rule does not apply
    to backticks. A backslash before a line break is never a raw break. -/
private def walk (q : Char) : List Char → Option (Feature × List Char)
  | [] => if quote q then some (.unterminated, []) else none
  | '\\' :: c :: cs =>
    if c == q || c == '\\' then walk q cs
    else do
      let (encoded, tail) ← segment q cs
      return (← classify c encoded, tail)
  | c :: cs =>
    if c == q || c == '\\' then none
    else if (c == '\n' || c == '\r') && quote q && afterLine q cs then some (.rawLine, [])
    else if c.toNat ≥ 32 && c.toNat < 127 && !(template q && c == '$') then walk q cs
    else none

private def terminal : List Char → Bool
  | [] | ['\n'] | ['\r'] | ['\r', '\n'] => true
  | _ => false

/-- Three adjacent equal quotes leave an unfinished literal after a closed
    empty literal. The triple form must be at the end of the source. -/
private def quoted (q : Char) (cs : List Char) : Option Claim :=
  match cs with
  | a :: b :: tail =>
    if quote q && q == a && q == b && terminal tail then
      some ⟨.quoted, .unterminated⟩
    else ordinary q cs
  | _ => ordinary q cs
where
  ordinary (q : Char) (cs : List Char) : Option Claim := do
    let (feature, tail) ← walk q cs
    if Header.ends tail then some ⟨if template q then .untagged else .quoted, feature⟩
    else none

private def readWord : List Char → Option (String × List Char)
  | [] => none
  | c :: cs => do
    let (.word name, tail) ← lexOne c cs | none
    return (name, Header.trim tail.rest)

private def expect (p : String) (cs : List Char) : Option (List Char) :=
  (Header.takeText p cs).map Header.trim

private def prologue (wrapped : Bool) (cs : List Char) : Option Claim := do
  let (kw, rest) ← readWord cs
  if kw != "function" then none
  else
    let params ← if wrapped then some rest else (readWord rest).map Prod.snd
    let openBody ← expect "()" params
    let first ← expect "{" openBody
    let q :: chars ← some first | none
    if !quote q then none
    else
      let (.numericEscape, tail) ← walk q chars | none
      let next ← expect ";" (Header.trim tail)
      let semicolon ← expect "\"use strict\"" next <|> expect "'use strict'" next
      let close ← expect ";" semicolon
      let after ← expect "}" close
      let final ← if wrapped then expect ")" after else some after
      if Header.ends final then some ⟨.strictPrologue, .numericEscape⟩ else none

def recognize : List Char → Option Claim
  | [] => none
  | '(' :: cs => prologue true (Header.trim cs)
  | c :: cs =>
    if quote c || template c then quoted c cs
    else prologue false (c :: cs)

inductive Reason where
  | numericEscape | fixedHex | codePoint | rawLine | unterminated
  deriving Repr, DecidableEq

def reason (claim : Claim) : Reason :=
  match claim.feature with
  | .numericEscape => .numericEscape
  | .fixed _ _ => .fixedHex
  | .braced _ _ => .codePoint
  | .rawLine => .rawLine
  | .unterminated => .unterminated

def inspect (strict : Bool) (text : String) : Option Claim :=
  Header.inspect recognize strict text

def check (strict : Bool) (text : String) : Option Reason := do
  let claim ← inspect strict text
  if permitted strict claim then none else some (reason claim)

def rejects (strict : Bool) (text : String) : Bool := (check strict text).isSome

abbrev Isolated := Header.Isolated recognize

def SyntaxError (strict : Bool) (text : String) : Prop :=
  ∃ claim, Isolated strict text claim ∧ ¬ Permitted strict claim

theorem inspect_iff {strict text claim} :
    inspect strict text = some claim ↔ Isolated strict text claim := Header.inspect_iff

theorem explains {strict text why} (h : check strict text = some why) :
    ∃ claim, Isolated strict text claim ∧ permitted strict claim = false ∧ reason claim = why := by
  unfold check at h
  cases seen : inspect strict text with
  | none => rw [seen] at h; cases h
  | some claim =>
    rw [seen] at h
    change (if permitted strict claim then none else some (reason claim)) = some why at h
    cases ok : permitted strict claim with
    | true => rw [ok] at h; cases h
    | false =>
      rw [ok] at h
      cases h
      exact ⟨claim, inspect_iff.mp seen, ok, rfl⟩

theorem sound {strict text reason} (h : check strict text = some reason) :
    SyntaxError strict text := by
  obtain ⟨claim, iso, bad, _⟩ := explains h
  refine ⟨claim, iso, ?_⟩
  intro allowed
  rw [allowed.checked] at bad
  cases bad

theorem rejects_sound {strict text} (h : rejects strict text = true) :
    SyntaxError strict text := by
  unfold rejects at h
  cases found : check strict text with
  | none => rw [found] at h; cases h
  | some _ => exact sound found

theorem SyntaxError.excludes {strict text} (bad : SyntaxError strict text)
    (Script : Bool → String → Prop)
    (necessary : ∀ s t c, Script s t → Isolated s t c → Permitted s c) :
    ¬ Script strict text := by
  obtain ⟨claim, iso, bad⟩ := bad
  intro script
  exact bad (necessary strict text claim script iso)

theorem control {strict text claim} (seen : inspect strict text = some claim)
    (ok : Permitted strict claim) : ¬ SyntaxError strict text := by
  have recognized := inspect_iff.mp seen
  rintro ⟨_, isolated, invalid⟩
  cases recognized.unique isolated
  exact invalid ok

theorem SyntaxError.strict {text} (raw : SyntaxError false text) : SyntaxError true text := by
  obtain ⟨claim, iso, bad⟩ := raw
  exact ⟨claim, iso.strict, fun h => bad h.sloppy⟩

theorem both {text reason} (h : check false text = some reason) :
    SyntaxError false text ∧ SyntaxError true text := by
  have raw := sound h
  exact ⟨raw, raw.strict⟩

theorem rejects_both {text} (h : rejects false text = true) :
    SyntaxError false text ∧ SyntaxError true text := by
  have raw := rejects_sound h
  exact ⟨raw, raw.strict⟩

end JsProof.Test262.Negative.Strings
