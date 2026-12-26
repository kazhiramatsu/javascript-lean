import TestNegativeHeader

/-!
Sufficient local violations for an isolated RegExp literal, ECMA-262 (2025)
§§12.9.5, 13.2.7, 22.2.1 and Annex B.1.2. The scanner and the necessary
pattern conditions are independent of the host RegExp implementation.
-/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Negative.RegExp

local instance (priority := high) : BEq Char := ⟨fun a b => decide (a = b)⟩
local instance (priority := high) : BEq String := ⟨fun a b => decide (a = b)⟩

private def digit (c : Char) : Bool := '0' ≤ c && c ≤ '9'
private def letter (c : Char) : Bool :=
  ('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z')
private def first (c : Char) := letter c || c == '$' || c == '_'
private def part (c : Char) := first c || digit c

def asciiName : List Char → Bool
  | [] => false
  | c :: cs => first c && cs.all part

private def sameChar (x y : Char) := decide (x = y)
private def sameName (x y : String) := decide (x = y)

inductive Unique (eqb : α → α → Bool) : List α → Prop where
  | nil : Unique eqb []
  | cons : xs.any (eqb x) = false → Unique eqb xs → Unique eqb (x :: xs)

def unique (eqb : α → α → Bool) : List α → Bool
  | [] => true
  | x :: xs => !(xs.any (eqb x)) && unique eqb xs

theorem Unique.checked {eqb : α → α → Bool} {xs} (h : Unique eqb xs) :
    unique eqb xs = true := by
  induction h with
  | nil => rfl
  | cons no _ ih => rw [unique, no, ih]; rfl

theorem unique_iff {eqb : α → α → Bool} {xs} :
    unique eqb xs = true ↔ Unique eqb xs := by
  constructor
  · intro h
    induction xs with
    | nil => exact .nil
    | cons x xs ih =>
      rw [unique] at h
      cases seen : xs.any (eqb x) with
      | true => rw [seen] at h; cases h
      | false =>
        rw [seen] at h
        exact .cons seen (ih h)
  · exact Unique.checked

private def modifier (c : Char) := c == 'i' || c == 'm' || c == 's'
private def flag (c : Char) :=
  modifier c || c == 'd' || c == 'g' || c == 'u' || c == 'v' || c == 'y'

def flagsOK (flags : List Char) :=
  flags.all flag && unique sameChar flags &&
    !(flags.any (sameChar 'u') && flags.any (sameChar 'v'))

def refsOK (unicode : Bool) (defs : List String) (uses : List (Option String)) : Bool :=
  if unicode || !defs.isEmpty then uses.all fun use => use.any fun s => defs.any (sameName s)
  else true

/-- Selected decimal blocks. Their characters can continue a name but
    cannot start one. This check also applies after surrogate pairing. -/
def decimalBlock (n : Nat) : Bool :=
  (0x30 ≤ n && n ≤ 0x39) || (0x660 ≤ n && n ≤ 0x669) ||
  (0x6f0 ≤ n && n ≤ 0x6f9) || (0xff10 ≤ n && n ≤ 0xff19) ||
  (0x104a0 ≤ n && n ≤ 0x104a9) || (0x1d7ce ≤ n && n ≤ 0x1d7ff)

/-- A conservative necessary condition for one non-ASCII name character.
    The symbol and surrogate exclusions are disjoint from both ID_Start and ID_Continue
    in Unicode 16.0 (DerivedCoreProperties.txt). No positive Unicode
    identifier classification is inferred from absence in this list. -/
def possibleNameCode (initial : Bool) (n : Nat) : Bool :=
  !(initial && decimalBlock n) && n < 0x10fffe && !(0xd800 ≤ n && n ≤ 0xdfff) &&
    !(0x2500 ≤ n && n ≤ 0x2775) && !(0x1f000 ≤ n && n ≤ 0x1faff)

inductive Legacy where
  | identityEscape | controlEscape | decimalEscape | rangeEndpoint | brace
  deriving Repr

inductive Claim where
  | unclosed | rawLine | missingOperand | missingNameEnd | invalidNameEscape
  | flags (chars : List Char)
  | modifiers (colon dash : Bool) (combined : List Char)
  | groups (unicode : Bool) (defs : List String) (uses : List (Option String))
  | name (chars : List Char)
  | nameCode (initial : Bool) (code : Nat)
  | bounds (lower upper : Nat)
  | assertion (unicode behind : Bool)
  | legacy (unicode : Bool) (kind : Legacy)
  | codePoint (unicode : Bool) (value : Option Nat)
  deriving Repr

/-- Group-name uniqueness is required only on the recognized single
    sequence of atoms. Alternatives with disjoint participating groups
    are deliberately outside the projection. -/
inductive Permitted (_strict : Bool) : Claim → Prop where
  | flags : chars.all flag = true → Unique sameChar chars →
      (chars.any (sameChar 'u') && chars.any (sameChar 'v')) = false →
      Permitted _strict (.flags chars)
  | modifiers : chars.all modifier = true → Unique sameChar chars →
      (dash && chars.isEmpty) = false → Permitted _strict (.modifiers true dash chars)
  | groups : Unique sameName defs → refsOK u defs uses = true →
      Permitted _strict (.groups u defs uses)
  | name : asciiName chars = true → Permitted _strict (.name chars)
  | nameCode : possibleNameCode initial n = true → Permitted _strict (.nameCode initial n)
  | bounds : a ≤ b → Permitted _strict (.bounds a b)
  | lookahead : Permitted _strict (.assertion false false)
  | legacy : Permitted _strict (.legacy false kind)
  | oldPoint : Permitted _strict (.codePoint false n)
  | point : n ≤ 0x10ffff → Permitted _strict (.codePoint true (some n))

def permitted (_strict : Bool) : Claim → Bool
  | .flags chars => flagsOK chars
  | .modifiers colon dash chars =>
    colon && chars.all modifier && unique sameChar chars && !(dash && chars.isEmpty)
  | .groups u defs uses => unique sameName defs && refsOK u defs uses
  | .name chars => asciiName chars
  | .nameCode initial n => possibleNameCode initial n
  | .bounds a b => a ≤ b
  | .assertion u behind => !u && !behind
  | .legacy u _ => !u
  | .codePoint u n => !u || n.any (fun v => v ≤ 0x10ffff)
  | _ => false

theorem Permitted.checked {strict claim} (ok : Permitted strict claim) :
    permitted strict claim = true := by
  cases ok with
  | flags all uniq modes => rw [permitted, flagsOK, all, uniq.checked, modes]; rfl
  | modifiers all uniq used => rw [permitted, all, uniq.checked, used]; rfl
  | groups uniq resolved => rw [permitted, uniq.checked, resolved]; rfl
  | name h | nameCode h => exact h
  | bounds h | point h => exact decide_eq_true h
  | lookahead | legacy | oldPoint => rfl

theorem Permitted.sloppy {claim} (ok : Permitted true claim) : Permitted false claim := by
  cases ok with
  | flags a b c => exact .flags a b c
  | modifiers a b c => exact .modifiers a b c
  | groups a b => exact .groups a b
  | name h => exact .name h
  | nameCode h => exact .nameCode h
  | bounds h => exact .bounds h
  | lookahead => exact .lookahead
  | legacy => exact .legacy
  | oldPoint => exact .oldPoint
  | point h => exact .point h

/-! ### Lexical goal at an isolated expression statement -/

private def span (p : Char → Bool) : List Char → List Char × List Char
  | [] => ([], [])
  | c :: cs =>
    if p c then
      let (xs, ys) := span p cs
      (c :: xs, ys)
    else ([], c :: cs)

private def dropBreak (c : Char) (cs : List Char) :=
  if c.toNat == 226 then cs.drop 2 else cs

private def extraBreak : List Char → List Char
  | [] => []
  | c :: cs => if Header.separator c cs then dropBreak c cs else c :: cs

private def lineTail (c : Char) (cs : List Char) : Bool :=
  let rest := extraBreak (dropBreak c cs)
  match rest with
  | '/' :: suffix => Header.ends suffix
  | _ => Header.ends rest

inductive Scan where
  | issue (claim : Claim)
  | literal (pattern flags : List Char)
  deriving Repr

private def afterSlash (raw rest : List Char) : Option Scan :=
  let (flags, after) := span (fun c => part c || c == '\\') rest
  if Header.ends after then some (.literal raw flags)
  else
    match Header.takeText "/.source" after with
    | some tail => if Header.ends tail then some (.issue .missingOperand) else none
    | none => none

/-- Backslash quotes one non-terminator. A slash inside a flat character
    class does not terminate the literal. Nested classes are unsupported. -/
def scan (inClass : Bool) (rev : List Char) : List Char → Option Scan
  | [] => some (.issue .unclosed)
  | '\\' :: c :: cs =>
    if Header.separator c cs then
      if lineTail c cs then some (.issue .rawLine) else none
    else scan inClass (c :: '\\' :: rev) cs
  | c :: cs =>
    if Header.separator c cs then
      if lineTail c cs then some (.issue .rawLine) else none
    else if c == '/' && !inClass then afterSlash rev.reverse cs
    else if c == '[' then
      if inClass then none else scan true (c :: rev) cs
    else if c == ']' then scan false (c :: rev) cs
    else scan inClass (c :: rev) cs

private def blank (c : Char) := c == ' ' || c == '\n' || c == '\r' || c == '\t'

def literal : List Char → Option Scan
  | '/' :: '*' :: '/' :: rest =>
    if rest.all blank then some (.issue .unclosed) else none
  | '/' :: '*' :: _ | '/' :: '/' :: _ => none
  | '/' :: rest => scan false [] rest
  | '.' :: rest => do
    let tail ← Header.takeText "source" rest
    if Header.ends tail then some (.issue .missingOperand) else none
  | _ => none

/-! ### Modifiers and quantifiers -/

private def headChar (c : Char) :=
  letter c || digit c || c == '-' || c == '\\' || c == '{' || c == '}' ||
    c.toNat == 0 || c.toNat ≥ 128

/-- Only the modifier form can begin with this restricted header. No
    lookaround, named capture, body alternation or nested group is consumed. -/
private def readModifiers : List Char → Option Claim
  | '(' :: '?' :: cs =>
    let (head, rest) := span headChar cs
    let colon := match rest with
      | [':', c, ')'] => letter c || c == '.'
      | _ => false
    let missing := match rest with
      | [')'] => true
      | _ => false
    if !colon && !missing then none
    else
      let (plus, tail) := span (fun c => c != '-') head
      match tail with
      | [] => some (.modifiers colon false plus)
      | _ :: minus => some (.modifiers colon true (plus ++ minus))
  | _ => none

private def natural (cs : List Char) :=
  cs.foldl (fun n c => n * 10 + (c.toNat - 48)) 0

private def quantifier : List Char → Option (Nat × Option Nat)
  | ['?'] => some (0, some 1)
  | ['+'] => some (1, none)
  | ['*'] => some (0, none)
  | '{' :: cs =>
    let (lo, tail) := span digit cs
    if lo.isEmpty then none
    else
      match tail with
      | ['}'] => some (natural lo, some (natural lo))
      | [',', '}'] => some (natural lo, none)
      | ',' :: more =>
        let (hi, endChars) := span digit more
        match endChars with
        | ['}'] => if hi.isEmpty then none else some (natural lo, some (natural hi))
        | _ => none
      | _ => none
  | _ => none

private def quantified (u : Bool) (cs : List Char) : Option Claim :=
  if (quantifier cs).isSome then some .missingOperand
  else
    match cs with
    | '.' :: '(' :: '?' :: '<' :: rel :: '.' :: ')' :: q =>
      if (rel == '=' || rel == '!') && (quantifier q).isSome
      then some (.assertion u true) else none
    | '.' :: '(' :: '?' :: rel :: '.' :: ')' :: q =>
      if (rel == '=' || rel == '!') && (quantifier q).isSome
      then some (.assertion u false) else none
    | c :: q => do
      let (lo, some hi) ← quantifier q | none
      if letter c || c == '.' then some (.bounds lo hi) else none
    | [] => none

/-! ### Restricted captures, references and Unicode escapes -/

private def hex (c : Char) : Option Nat :=
  if digit c then some (c.toNat - 48)
  else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 87)
  else if 'A' ≤ c && c ≤ 'F' then some (c.toNat - 55)
  else none

private def accHex (n : Nat) : List Char → Option Nat
  | [] => some n
  | c :: cs => (hex c).bind fun d => accHex (n * 16 + d) cs

private def bracedValue (cs : List Char) : Option Nat :=
  match cs.reverse with
  | '}' :: rev => if rev.isEmpty then none else accHex 0 rev.reverse
  | _ => none

private def continuation (c : Char) := 128 ≤ c.toNat && c.toNat < 192

/-- The source is a Lean UTF-8 String. Only a final code point in a name
    is projected here. Surrogate pairs are combined before classification. -/
private def finalCode : List Char → Option Nat
  | ['\\', 'u', a, b, c, d, '\\', 'u', e, f, g, h] => do
    let hi ← accHex 0 [a, b, c, d]
    let lo ← accHex 0 [e, f, g, h]
    if 0xd800 ≤ hi && hi ≤ 0xdbff && 0xdc00 ≤ lo && lo ≤ 0xdfff then
      some (0x10000 + (hi - 0xd800) * 1024 + (lo - 0xdc00))
    else none
  | '\\' :: 'u' :: '{' :: cs => bracedValue cs
  | ['\\', 'u', a, b, c, d] => accHex 0 [a, b, c, d]
  | [a, b, c] =>
    if 224 ≤ a.toNat && a.toNat < 240 && continuation b && continuation c then
      some (((a.toNat - 224) * 64 + (b.toNat - 128)) * 64 + (c.toNat - 128))
    else none
  | [a, b, c, d] =>
    if 240 ≤ a.toNat && a.toNat < 245 && continuation b &&
        continuation c && continuation d then
      some ((((a.toNat - 240) * 64 + (b.toNat - 128)) * 64 +
        (c.toNat - 128)) * 64 + (d.toNat - 128))
    else none
  | _ => none

private def bodyChar (c : Char) := letter c || c == '.'

private def nameIssue (cs : List Char) : Option Claim :=
  if cs.all (fun c => part c || c == ':') then
    if asciiName cs then none else some (.name cs)
  else
    let (before, tail) := span part cs
    match tail with
    | ['\\'] => some .invalidNameEscape
    | _ => (finalCode tail).map (Claim.nameCode before.isEmpty)

/-- A lone empty capture name or a missing delimiter is identified from
    positive punctuation. Lookbehind prefixes cannot be treated as names. -/
private def singleCapture (u : Bool) : List Char → Option Claim
  | '(' :: '?' :: '<' :: cs =>
    let (name, tail) := span (fun c => c != '>') cs
    match tail with
    | ['>', value, ')'] => if bodyChar value then nameIssue name else none
    | ['>', '\\', 'a', ')'] =>
      if asciiName name then some (.legacy u .identityEscape) else none
    | [] =>
      match name.reverse with
      | ')' :: rev => if asciiName rev.reverse then some .missingNameEnd else none
      | _ => none
    | _ => none
  | _ => none

private structure Groups where
  defs : List String
  uses : List (Option String)

/-- Forward references are checked against all definitions. This grammar
    consumes the full sequence, excluding disjunctions and nested patterns.
    Escaped spellings never participate in raw name equality. -/
private def sequence : Nat → List Char → Option Groups
  | _, [] => some ⟨[], []⟩
  | fuel + 1, '(' :: '?' :: '<' :: cs => do
    let (name, rest) := span part cs
    let '>' :: value :: ')' :: tail ← some rest | none
    if !asciiName name || !bodyChar value then none
    else
      let more ← sequence fuel tail
      return ⟨String.ofList name :: more.defs, more.uses⟩
  | fuel + 1, '\\' :: 'k' :: cs => do
    let (ref, tail) := reference cs
    let more ← sequence fuel tail
    return ⟨more.defs, ref :: more.uses⟩
  | _, _ => none
where
  reference : List Char → Option String × List Char
    | '<' :: cs =>
      let (name, tail) := span part cs
      match tail with
      | '>' :: rest => (if asciiName name then some (String.ofList name) else none, rest)
      | _ => (none, tail)
    | cs => (none, cs)

private def classEscape (c : Char) :=
  c == 'd' || c == 'D' || c == 's' || c == 'S' || c == 'w' || c == 'W'

private def escapes (u : Bool) : List Char → Option Claim
  | ['\\', 'c', c] => if digit c then some (.legacy u .controlEscape) else none
  | ['\\', c] =>
    if digit c && c != '0' then some (.legacy u .decimalEscape)
    else if c == 'M' || c == 'a' then some (.legacy u .identityEscape)
    else none
  | ['{'] => some (.legacy u .brace)
  | '\\' :: 'u' :: '{' :: rest =>
    if rest.all (fun c => letter c || digit c || c == '_' || c == '}' || c == ',') then
      let (digits, suffix) := span (fun c => c != '}') rest
      match suffix with
      | ['}'] => some (.codePoint u (if digits.isEmpty then none else accHex 0 digits))
      | _ => none
    else none
  | ['[', '\\', a, '-', '\\', b, ']'] =>
    if classEscape a && classEscape b then some (.legacy u .rangeEndpoint) else none
  | ['[', '\\', a, '-', b, ']'] =>
    if classEscape a && letter b then some (.legacy u .rangeEndpoint) else none
  | ['[', a, '-', '\\', b, ']'] =>
    if (letter a || a == '%' || a == '-') && classEscape b then
      some (.legacy u .rangeEndpoint)
    else none
  | _ => none

def pattern (u : Bool) (raw : List Char) : Option Claim :=
  readModifiers raw <|> quantified u raw <|> escapes u raw <|> singleCapture u raw <|>
    (sequence raw.length raw).map (fun groups => .groups u groups.defs groups.uses)

def recognize (cs : List Char) : Option Claim := do
  match ← literal cs with
  | .issue claim => some claim
  | .literal raw flags =>
    if flagsOK flags then pattern (flags.any (fun c => c == 'u' || c == 'v')) raw
    else some (.flags flags)

inductive Reason where
  | unclosed | rawLine | missingOperand | flags | modifiers | capture
  | bounds | assertion | unicodeEscape | rangeEndpoint
  deriving Repr, DecidableEq

def reason : Claim → Reason
  | .unclosed => .unclosed
  | .rawLine => .rawLine
  | .missingOperand => .missingOperand
  | .flags _ => .flags
  | .modifiers _ _ _ => .modifiers
  | .bounds _ _ => .bounds
  | .assertion _ _ => .assertion
  | .legacy _ .rangeEndpoint => .rangeEndpoint
  | .legacy _ _ | .codePoint _ _ => .unicodeEscape
  | _ => .capture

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

end JsProof.Test262.Negative.RegExp
