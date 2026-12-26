import TestNegativeLex

/-!
ASCII spelling of ECMAScript IdentifierName, including ordinary four-digit
and braced Unicode escapes. Escapes are decoded before classification.
Any escape outside the supported identifier alphabet gives no certificate.
-/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Negative.Names

local instance (priority := high) : BEq Char := ⟨fun x y => decide (x = y)⟩
local instance (priority := high) : BEq String := ⟨fun x y => decide (x = y)⟩

private theorem follow {xs ys zs} (a : Suffix xs ys) (b : Suffix ys zs) : Suffix xs zs := by
  induction a with
  | same => exact b
  | skip _ ih => exact .skip (ih b)

private def thenTail (a : Tail xs) (b : Tail a.rest) : Tail xs :=
  ⟨b.rest, follow a.suffix b.suffix⟩

private def start (c : Char) : Bool :=
  c == '_' || c == '$' || ('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z')
private def part (c : Char) := start c || ('0' ≤ c && c ≤ '9')

def hex (c : Char) : Option Nat :=
  if '0' ≤ c && c ≤ '9' then some (c.toNat - 48)
  else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 87)
  else if 'A' ≤ c && c ≤ 'F' then some (c.toNat - 55)
  else none

private def braced : Nat → Nat → Bool → (cs : List Char) → Option (Nat × Tail cs)
  | _, n, true, '}' :: rest => some (n, skip '}' (here rest))
  | fuel + 1, n, _, c :: cs => do
    let digit ← hex c
    let (value, tail) ← braced fuel (16 * n + digit) true cs
    return (value, skip c tail)
  | _, _, _, _ => none

/-- The backslash has already been consumed. Maximum brace width is six.
    This limit is conservative, including for extra leading zeroes. -/
def escape : (cs : List Char) → Option (Nat × Tail cs)
  | 'u' :: '{' :: cs => do
    let (value, tail) ← braced 6 0 false cs
    return (value, skip 'u' (skip '{' tail))
  | 'u' :: a :: b :: c :: d :: rest => do
    let x ← hex a
    let y ← hex b
    let z ← hex c
    let w ← hex d
    return (((16 * x + y) * 16 + z) * 16 + w,
      skip 'u' (skip a (skip b (skip c (skip d (here rest))))))
  | _ => none

def point (c : Char) (cs : List Char) : Option (Char × Tail cs) :=
  if c == '\\' then do
    let (n, tail) ← escape cs
    if n < 128 then some (Char.ofNat n, tail) else none
  else some (c, here cs)

structure Spelled where
  text : String
  escaped : Bool
  deriving Repr

def Spelled.raw (s : Spelled) (keyword : String) : Bool := !s.escaped && s.text == keyword

structure WordTail (cs : List Char) where
  characters : List Char
  escaped : Bool
  tail : Tail cs

/-- Identifier continuations are consumed maximally. Reaching the budget
    without a delimiter fails, so a long name cannot be truncated to a word. -/
def continueName : Nat → (cs : List Char) → Option (WordTail cs)
  | _, [] => some ⟨[], false, here []⟩
  | 0, _ :: _ => none
  | n + 1, c :: cs =>
    if part c || c == '\\' then do
      let (decoded, tail) ← point c cs
      if !part decoded then none
      else
        let more ← continueName n tail.rest
        return ⟨decoded :: more.characters, c == '\\' || more.escaped,
          skip c (thenTail tail more.tail)⟩
    else some ⟨[], false, here (c :: cs)⟩

def readName (c : Char) (cs : List Char) : Option (Spelled × Tail cs) := do
  let (decoded, tail) ← point c cs
  if !start decoded then none
  else
    let more ← continueName 64 tail.rest
    return (⟨String.ofList (decoded :: more.characters), c == '\\' || more.escaped⟩,
      thenTail tail more.tail)

inductive T where
  | word (name : Spelled)
  | number | equal | arrow | colon
  | semi | lp | rp | lc | rc
  | directive | space | barrier
  deriving Repr

private def convert : Token → Option T
  | .literal => some .number
  | .lp => some .lp
  | .rp => some .rp
  | .lc => some .lc
  | .rc => some .rc
  | .semi => some .semi
  | .space => some .space
  | .barrier => some .barrier
  | .directive => some .directive
  | _ => none

private def symbol (c : Char) (cs : List Char) : Option (T × Tail cs) :=
  match c, cs with
  | '=', '>' :: rest => some (.arrow, skip '>' (here rest))
  | '=', '=' :: _ => none
  | '=', rest => some (.equal, here rest)
  | ':', rest => some (.colon, here rest)
  | ch, rest => do
    let (tok, tail) ← lexOne ch rest
    return (← convert tok, tail)

/-- Token characters are ASCII. Only comment interiors can consume higher
    bytes, using the ordinary slash scanner. -/
def token (c : Char) (cs : List Char) : Option (T × Tail cs) :=
  if c.toNat ≥ 128 then none
  else if start c || c == '\\' then (readName c cs).map fun (s, tail) => (.word s, tail)
  else symbol c cs

def scan : Nat → List Char → Option (List T)
  | _, [] => some []
  | 0, _ :: _ => none
  | fuel + 1, c :: cs =>
    match token c cs with
    | none => none
    | some (k, tail) => (scan fuel tail.rest).map (k :: ·)

/-- UTF-8 prefixes 0xe0 and up are excluded throughout. Thus neither U+2028
    nor U+2029 can terminate a line comment invisibly. ASCII and two-byte
    UTF-8 text are supported inside comments. -/
def byteSafe (cs : List Char) : Bool := cs.all fun c => c.toNat < 224

def lex (s : String) : Option (List T) :=
  if byteSafe (bytes s) then scan s.utf8ByteSize (bytes s) else none

inductive Scanned : List Char → List T → Prop where
  | done : Scanned [] []
  | emit : token c cs = some (k, tail) → Scanned tail.rest ts →
      Scanned (c :: cs) (k :: ts)

theorem scan_sound {fuel cs ts} (h : scan fuel cs = some ts) : Scanned cs ts := by
  induction fuel generalizing cs ts with
  | zero =>
    cases cs with
    | nil => cases h; exact .done
    | cons => cases h
  | succ n ih =>
    cases cs with
    | nil => cases h; exact .done
    | cons c cs =>
      cases step : token c cs with
      | none => rw [scan, step] at h; cases h
      | some pair =>
        obtain ⟨k, tail⟩ := pair
        rw [scan, step] at h
        change (scan n tail.rest).map (k :: ·) = some ts at h
        cases next : scan n tail.rest with
        | none => rw [next] at h; cases h
        | some rest =>
          rw [next] at h
          cases h
          exact .emit step (ih next)

theorem lex_sound {s ts} (h : lex s = some ts) :
    byteSafe (bytes s) = true ∧ Scanned (bytes s) ts := by
  unfold lex at h
  split at h
  · exact ⟨by assumption, scan_sound h⟩
  · cases h

theorem Scanned.covered {cs ts} (h : Scanned cs ts) :
    ∃ chunks : List (List Char), chunks.flatten = cs ∧ chunks.length = ts.length ∧
      chunks.all (fun chunk => !chunk.isEmpty) = true := by
  induction h with
  | done => exact ⟨[], rfl, rfl, rfl⟩
  | @emit c cs k tail ts _ _ ih =>
    obtain ⟨chunk, eq⟩ := tail.suffix.witness
    obtain ⟨chunks, flat, size, all⟩ := ih
    refine ⟨(c :: chunk) :: chunks, ?_, ?_, ?_⟩
    · rw [List.flatten_cons, flat]; exact congrArg (List.cons c) eq.symm
    · exact congrArg Nat.succ size
    · exact all

/-!
Necessary Identifier conditions from ECMAScript 2025 §§12.7 and 13.1.
The fragment is Script code outside async functions and generators.
In particular, await is not a reserved identifier in this context.
-/
def reserved (s : String) : Bool :=
  ["break", "case", "catch", "class", "const", "continue", "debugger", "default",
   "delete", "do", "else", "enum", "export", "extends", "false", "finally", "for",
   "function", "if", "import", "in", "instanceof", "new", "null", "return", "super",
   "switch", "this", "throw", "true", "try", "typeof", "var", "void", "while",
   "with"].any (fun w => s == w)

def strictWord (s : String) : Bool :=
  ["implements", "interface", "let", "package", "private", "protected", "public",
   "static", "yield"].any (fun w => s == w)

def restricted (s : String) : Bool := s == "eval" || s == "arguments"

inductive Role where
  | binding | reference | label | write
  deriving Repr

def Role.writes : Role → Bool
  | .binding | .write => true
  | .reference | .label => false

inductive NameReason where
  | reservedWord | strictWord | restrictedWrite
  deriving Repr, DecidableEq

structure Requirement where
  role : Role
  word : Spelled
  deriving Repr

/-- Only the decoded identifier matters for these restrictions. -/
structure Permitted (strict : Bool) (req : Requirement) : Prop where
  ordinary : reserved req.word.text = false
  contextual : strict = true → strictWord req.word.text = false
  writable : strict = true → req.role.writes = true → restricted req.word.text = false

def violation (strict : Bool) (req : Requirement) : Option NameReason :=
  if reserved req.word.text then some .reservedWord
  else if strict && strictWord req.word.text then some .strictWord
  else if strict && req.role.writes && restricted req.word.text then some .restrictedWrite
  else none

theorem Permitted.accepted {strict req} (ok : Permitted strict req) :
    violation strict req = none := by
  unfold violation
  rw [ok.ordinary]
  cases strict with
  | false => rfl
  | true =>
    rw [ok.contextual rfl]
    cases writes : req.role.writes with
    | false => rfl
    | true => rw [ok.writable rfl writes]; rfl

theorem Permitted.sloppy {req} (h : Permitted true req) : Permitted false req :=
  ⟨h.ordinary, (fun e => nomatch e), fun e => nomatch e⟩

theorem violation_sound {strict req reason} (h : violation strict req = some reason) :
    ¬ Permitted strict req := by
  intro ok
  rw [ok.accepted] at h
  cases h

theorem escape_irrelevant (strict : Bool) (role : Role) (text : String) :
    violation strict ⟨role, ⟨text, true⟩⟩ = violation strict ⟨role, ⟨text, false⟩⟩ := by
  rfl

def outerBinding (s : Spelled) :=
  !reserved s.text && !strictWord s.text && !restricted s.text

/-- Unescaped literal and this assignments are covered by the target checker. -/
def assignmentName (s : Spelled) :=
  s.escaped || !(s.text == "true" || s.text == "false" || s.text == "null" || s.text == "this")

/-- Property names followed by a colon impose no Identifier restriction.
    Only the shorthand property on the left is projected below. -/
inductive Position : List T → Requirement → Prop where
  | decl : kw.raw "var" = true →
      Position [.word kw, .word s] ⟨.binding, s⟩
  | init : kw.raw "var" = true →
      Position [.word kw, .word s, .equal, .number] ⟨.binding, s⟩
  | write : assignmentName s = true →
      Position [.word s, .equal, .number] ⟨.write, s⟩
  | label : Position [.word s, .colon] ⟨.label, s⟩
  | escaped : s.escaped = true → Position [.word s] ⟨.reference, s⟩
  | shorthand : Position [.lp, .lc, .word s, .rc, .rp] ⟨.reference, s⟩
  | arrow : kw.raw "var" = true → outerBinding lhs = true →
      Position [.word kw, .word lhs, .equal, .lp, .lc, .word s, .rc, .rp, .arrow, .lc, .rc]
        ⟨.binding, s⟩
  | pattern : kw.raw "var" = true → outerBinding lhs = true →
      Position [.word kw, .word lhs, .equal, .lc, .word s, .rc, .equal, .lc, .word key,
        .colon, .number, .rc] ⟨.write, s⟩

structure View (ts : List T) where
  req : Requirement
  position : Position ts req

def recognize : (ts : List T) → Option (View ts)
  | [.word kw, .word _] =>
    if h : kw.raw "var" then some ⟨_, .decl h⟩ else none
  | [.word kw, .word _, .equal, .number] =>
    if h : kw.raw "var" then some ⟨_, .init h⟩ else none
  | [.word s, .equal, .number] =>
    if h : assignmentName s then some ⟨_, .write h⟩ else none
  | [.word _, .colon] => some ⟨_, .label⟩
  | [.word s] => if h : s.escaped then some ⟨_, .escaped h⟩ else none
  | [.lp, .lc, .word _, .rc, .rp] => some ⟨_, .shorthand⟩
  | [.word kw, .word lhs, .equal, .lp, .lc, .word _, .rc, .rp, .arrow, .lc, .rc] =>
    if h : kw.raw "var" then
      if h' : outerBinding lhs then some ⟨_, .arrow h h'⟩ else none
    else none
  | [.word kw, .word lhs, .equal, .lc, .word _, .rc, .equal, .lc, .word _, .colon, .number, .rc] =>
    if h : kw.raw "var" then
      if h' : outerBinding lhs then some ⟨_, .pattern h h'⟩ else none
    else none
  | _ => none

/-! ### Complete Script variants and local witnesses -/

private def notSpace : T → Bool
  | .space => false
  | _ => true

private def barrier : T → Bool
  | .barrier => true
  | _ => false

private def semicolon : T → Bool
  | .semi => true
  | _ => false

private def directive (strict : Bool) (ts : List T) : Option (List T) :=
  if strict then
    match ts with
    | .directive :: .semi :: .barrier :: rest => some rest
    | _ => none
  else some ts

private def sentinel (ts : List T) : List T :=
  match ts with
  | .word s :: .lp :: .rp :: .semi :: rest =>
    if s.raw "$DONOTEVALUATE" then rest.dropWhile barrier else ts
  | _ => ts

/-- Extra explicit semicolons are empty statements at the end of a Script. -/
def isolate (strict : Bool) (ts : List T) : Option (List T) := do
  let rest ← directive strict (ts.filter notSpace)
  let stmt := sentinel (rest.dropWhile barrier)
  let .semi :: rev ← some (stmt.reverse.dropWhile barrier) | none
  return (rev.dropWhile semicolon).reverse

def inspect (strict : Bool) (text : String) : Option Requirement := do
  let ts ← lex (effective strict text)
  let body ← isolate strict ts
  return (← recognize body).req

def check (strict : Bool) (text : String) : Option NameReason :=
  (inspect strict text).bind (violation strict)

def rejects (strict : Bool) (text : String) : Bool := (check strict text).isSome

/-- The whole variant is lexed. The statement has a positive spelling
    derivation independent of how the expression recognizer is run. -/
def Isolated (strict : Bool) (text : String) (req : Requirement) : Prop :=
  let data := bytes (effective strict text)
  byteSafe data = true ∧ ∃ ts body, Scanned data ts ∧ isolate strict ts = some body ∧
    Position body req

def SyntaxError (strict : Bool) (text : String) : Prop :=
  ∃ req, Isolated strict text req ∧ ¬ Permitted strict req

theorem inspect_sound {strict text req} (h : inspect strict text = some req) :
    Isolated strict text req := by
  unfold inspect at h
  cases step : lex (effective strict text) with
  | none => rw [step] at h; cases h
  | some ts =>
    rw [step] at h
    change (isolate strict ts).bind (fun body =>
      (recognize body).bind (fun view => some view.req)) = some req at h
    cases iso : isolate strict ts with
    | none => rw [iso] at h; cases h
    | some body =>
      rw [iso] at h
      change (recognize body).bind (fun view => some view.req) = some req at h
      cases seen : recognize body with
      | none => rw [seen] at h; cases h
      | some view =>
        rw [seen] at h
        cases h
        obtain ⟨ascii, tokens⟩ := lex_sound step
        exact ⟨ascii, ts, body, tokens, iso, view.position⟩

theorem explains {strict text reason} (h : check strict text = some reason) :
    ∃ req, Isolated strict text req ∧ violation strict req = some reason := by
  unfold check at h
  cases parsed : inspect strict text with
  | none => rw [parsed] at h; cases h
  | some req =>
    rw [parsed] at h
    exact ⟨req, inspect_sound parsed, h⟩

theorem sound {strict text reason} (h : check strict text = some reason) :
    SyntaxError strict text := by
  obtain ⟨req, isolated, invalid⟩ := explains h
  exact ⟨req, isolated, violation_sound invalid⟩

theorem rejects_sound {strict text} (h : rejects strict text = true) :
    SyntaxError strict text := by
  unfold rejects at h
  cases found : check strict text with
  | none => rw [found] at h; cases h
  | some _ => exact sound found

/-- A link for any larger Script semantics with these necessary conditions. -/
theorem SyntaxError.excludes {strict text} (bad : SyntaxError strict text)
    (Script : Bool → String → Prop)
    (necessary : ∀ s t sh, Script s t → Isolated s t sh → Permitted s sh) :
    ¬ Script strict text := by
  obtain ⟨req, isolated, violation⟩ := bad
  intro script
  exact violation (necessary strict text req script isolated)

theorem Scanned.deterministic {cs ts us} (h : Scanned cs ts) (other : Scanned cs us) :
    ts = us := by
  induction h generalizing us with
  | done => cases other; rfl
  | emit step _ ih =>
    cases other with
    | emit alt next =>
      rw [step] at alt
      cases alt
      exact congrArg (List.cons _) (ih next)

theorem Position.unique {ts left right} (a : Position ts left) (b : Position ts right) :
    left = right := by
  cases a <;> cases b <;> rfl

theorem Isolated.unique {strict text left right}
    (a : Isolated strict text left) (b : Isolated strict text right) : left = right := by
  obtain ⟨_, ts, body, lex, iso, view⟩ := a
  obtain ⟨_, ts', body', lex', iso', view'⟩ := b
  cases lex.deterministic lex'
  rw [iso] at iso'
  cases iso'
  exact view.unique view'

/-- A positive derivation in an admitted name position rules out this local
    violation. The input may still fall outside a larger Script semantics. -/
theorem control {strict text req} (seen : inspect strict text = some req)
    (ok : Permitted strict req) : ¬ SyntaxError strict text := by
  have recognized := inspect_sound seen
  rintro ⟨_, isolated, invalid⟩
  cases recognized.unique isolated
  exact invalid ok

theorem bytes_directive (s : String) :
    bytes ("\"use strict\";\n" ++ s) = bytes "\"use strict\";\n" ++ bytes s := by rfl

theorem Scanned.strict {cs ts} (h : Scanned cs ts) :
    Scanned (bytes "\"use strict\";\n" ++ cs) (.directive :: .semi :: .barrier :: ts) := by
  let tail := skip 'u' (skip 's' (skip 'e' (skip ' ' (skip 's' (skip 't' (skip 'r'
    (skip 'i' (skip 'c' (skip 't' (skip '"' (here (';' :: '\n' :: cs))))))))))))
  exact .emit (tail := tail) (by rfl)
    (.emit (tail := here ('\n' :: cs)) (by rfl) (.emit (tail := here cs) (by rfl) h))

theorem isolate_strict (ts : List T) :
    isolate true (.directive :: .semi :: .barrier :: ts) = isolate false ts := by rfl

theorem Isolated.strict {text req} (raw : Isolated false text req) :
    Isolated true text req := by
  obtain ⟨small, ts, lhs, scan, frame, spelling⟩ := raw
  change byteSafe (bytes text) = true at small
  change Scanned (bytes text) ts at scan
  unfold Isolated
  rw [show effective true text = "\"use strict\";\n" ++ text from rfl, bytes_directive]
  refine ⟨?_, .directive :: .semi :: .barrier :: ts, lhs, scan.strict, ?_, spelling⟩
  · exact small
  · exact (isolate_strict ts).trans frame

theorem SyntaxError.strict {text} (raw : SyntaxError false text) : SyntaxError true text := by
  obtain ⟨req, iso, bad⟩ := raw
  exact ⟨req, iso.strict, fun h => bad h.sloppy⟩

theorem both {text reason} (h : check false text = some reason) :
    SyntaxError false text ∧ SyntaxError true text := by
  have raw := sound h
  exact ⟨raw, raw.strict⟩

end JsProof.Test262.Negative.Names
