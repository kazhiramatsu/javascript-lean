import TestNegativeLex

/-!
Sufficient violations of ECMAScript 2025 §12.9.3 for isolated numeric text.
The byte scanner deliberately keeps an entire candidate together. It does
not claim to emit a valid NumericLiteral for an invalid character sequence.
A separate necessary grammar handles the supported candidate families.
-/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Negative.Numerics

local instance (priority := high) : BEq Char := ⟨fun a b => decide (a = b)⟩
local instance (priority := high) : BEq String := ⟨fun a b => decide (a = b)⟩

private def decimal (c : Char) : Bool := '0' ≤ c && c ≤ '9'
private def letter (c : Char) : Bool :=
  ('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z')
private def alnum (c : Char) := decimal c || letter c || c == '_'
private def part (c : Char) := alnum c || c == '.' || c == '\\'

private def span : (cs : List Char) → List Char × Tail cs
  | [] => ([], here [])
  | c :: cs =>
    if part c then
      let (taken, tail) := span cs
      (c :: taken, skip c tail)
    else ([], here (c :: cs))

inductive T where
  | candidate (chars : List Char)
  | word (name : String)
  | equal | lp | rp | lb | rb | semi | directive | space | barrier
  deriving Repr

private def convert : Token → Option T
  | .word name => some (.word name)
  | .lp => some .lp
  | .rp => some .rp
  | .semi => some .semi
  | .space => some .space
  | .barrier => some .barrier
  | .directive => some .directive
  | _ => none

private def symbol (c : Char) (cs : List Char) : Option (T × Tail cs) :=
  match c, cs with
  | '=', '=' :: _ | '=', '>' :: _ => none
  | '=', rest => some (.equal, here rest)
  | '[', rest => some (.lb, here rest)
  | ']', rest => some (.rb, here rest)
  | ch, rest => do
    let (tok, tail) ← lexOne ch rest
    return (← convert tok, tail)

def token (c : Char) (cs : List Char) : Option (T × Tail cs) :=
  if decimal c || c == '.' then
    let (taken, tail) := span cs
    some (.candidate (c :: taken), tail)
  else symbol c cs

def scan : Nat → List Char → Option (List T)
  | _, [] => some []
  | 0, _ :: _ => none
  | fuel + 1, c :: cs =>
    match token c cs with
    | none => none
    | some (k, tail) => (scan fuel tail.rest).map (k :: ·)

def lex (s : String) : Option (List T) :=
  if ascii (bytes s) then scan s.utf8ByteSize (bytes s) else none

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
    ascii (bytes s) = true ∧ Scanned (bytes s) ts := by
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

/-! ### Necessary rules for digit runs and suffixes -/

inductive Radix where
  | binary | octal | decimal | hex
  deriving Repr

def digit : Radix → Char → Bool
  | .binary, c => c == '0' || c == '1'
  | .octal, c => '0' ≤ c && c ≤ '7'
  | .decimal, c => decimal c
  | .hex, c => decimal c || ('a' ≤ c && c ≤ 'f') || ('A' ≤ c && c ≤ 'F')

/-- DecimalDigits, BinaryDigits, OctalDigits and HexDigits with separators.
    Each run starts and ends with a digit. Adjacent separators are impossible. -/
inductive Digits (base : Radix) : List Char → Prop where
  | last : digit base c = true → Digits base [c]
  | more : digit base c = true → Digits base ds → Digits base (c :: ds)
  | sep : digit base c = true → Digits base ds → Digits base (c :: '_' :: ds)

def run (base : Radix) : Bool → List Char → Bool
  | afterDigit, [] => afterDigit
  | afterDigit, c :: cs =>
    if digit base c then run base true cs
    else if afterDigit && c == '_' then run base false cs
    else false

theorem Digits.checked {base ds} (h : Digits base ds) (afterDigit : Bool) :
    run base afterDigit ds = true := by
  induction h generalizing afterDigit with
  | last d => rw [run, d]; rfl
  | more d _ ih => rw [run, d]; exact ih true
  | sep d _ ih =>
    rw [run, d]
    have noSep : digit base '_' = false := by cases base <;> rfl
    change run base true ('_' :: _) = true
    rw [run, noSep]
    exact ih false

/-- The two automaton states record the need for a digit or the presence
    of a preceding digit. Induction proves exactness for each radix. -/
private theorem run_grammar (base : Radix) (ds : List Char) :
    (run base false ds = true → Digits base ds) ∧
    (∀ c, digit base c = true → run base true ds = true → Digits base (c :: ds)) := by
  induction ds with
  | nil =>
    constructor
    · intro h; cases h
    · intro c d _; exact .last d
  | cons d ds ih =>
    cases dig : digit base d with
    | true =>
      constructor
      · intro h
        rw [run, dig] at h
        exact ih.2 d dig h
      · intro c ok h
        rw [run, dig] at h
        exact .more ok (ih.2 d dig h)
    | false =>
      constructor
      · intro h
        rw [run, dig] at h
        cases h
      · intro c ok h
        rw [run, dig] at h
        cases sep : d == '_' with
        | false => rw [sep] at h; cases h
        | true =>
          have eq : d = '_' := of_decide_eq_true sep
          subst d
          exact .sep ok (ih.1 h)

theorem digits_iff {base ds} : run base false ds = true ↔ Digits base ds :=
  ⟨(run_grammar base ds).1, fun h => h.checked false⟩

def canonical : List Char → Bool
  | '0' :: _ :: _ => false
  | _ => true

def plain (cs : List Char) := cs.all decimal

inductive Shape where
  | integer (base : Radix) (big : Bool) (ds : List Char)
  | fraction (hasWhole big : Bool) (ds : List Char)
  | exponent (big : Bool)
  | adjacentIdentifier
  deriving Repr

/-- Prefix-free decimal spelling, a nondecimal digit run or a permitted
    legacy integer can account for an integer candidate. Neither a decimal
    point nor an exponent can be part of a BigIntLiteral. -/
inductive Permitted (strict : Bool) : Shape → Prop where
  | decimal : Digits .decimal ds → canonical ds = true →
      Permitted strict (.integer .decimal big ds)
  | legacy : strict = false → Digits .decimal ds → plain ds = true →
      Permitted strict (.integer .decimal false ds)
  | based : base ≠ .decimal → Digits base ds →
      Permitted strict (.integer base big ds)
  | fraction : Digits .decimal ds → Permitted strict (.fraction whole false ds)
  | point : Permitted strict (.fraction true false [])
  | exponent : Permitted strict (.exponent false)

def permitted (strict : Bool) : Shape → Bool
  | .integer .decimal big ds =>
    run .decimal false ds && (canonical ds || (!strict && !big && plain ds))
  | .integer base _ ds => run base false ds
  | .fraction whole big ds =>
    !big && ((whole && ds.isEmpty) || run .decimal false ds)
  | .exponent big => !big
  | .adjacentIdentifier => false

theorem Permitted.checked {strict shape} (h : Permitted strict shape) :
    permitted strict shape = true := by
  cases h with
  | decimal ds normal => rw [permitted, ds.checked, normal]; rfl
  | legacy mode ds plain =>
    rw [permitted, ds.checked, mode, plain]
    exact Bool.or_true _
  | @based base _ _ nonDec ds =>
    cases base with
    | decimal => exact False.elim (nonDec rfl)
    | _ => exact ds.checked false
  | fraction ds => rw [permitted, ds.checked]; exact Bool.or_true _
  | point | exponent => rfl

theorem Permitted.sloppy {shape} (h : Permitted true shape) : Permitted false shape := by
  cases h with
  | decimal ds normal => exact .decimal ds normal
  | legacy _ ds plain => exact .legacy rfl ds plain
  | based neq ds => exact .based neq ds
  | fraction ds => exact .fraction ds
  | point => exact .point
  | exponent => exact .exponent

inductive NumericReason where
  | digitRun | leadingZero | fractionalBigInt | adjacentIdentifier
  deriving Repr, DecidableEq

def reason : Shape → NumericReason
  | .integer .decimal _ ds => if canonical ds then .digitRun else .leadingZero
  | .integer _ _ _ | .fraction _ false _ => .digitRun
  | .fraction _ true _ | .exponent _ => .fractionalBigInt
  | .adjacentIdentifier => .adjacentIdentifier

def violation (strict : Bool) (shape : Shape) : Option NumericReason :=
  if permitted strict shape then none else some (reason shape)

theorem violation_sound {strict shape why} (h : violation strict shape = some why) :
    ¬ Permitted strict shape := by
  intro ok
  rw [violation, ok.checked] at h
  cases h

/-! ### Positive identification of the numeric family -/

private def nonemptyDigits (cs : List Char) := !cs.isEmpty && plain cs

private def splitRun : List Char → List Char × List Char
  | [] => ([], [])
  | c :: cs =>
    if decimal c || c == '_' then
      let (taken, tail) := splitRun cs
      (c :: taken, tail)
    else ([], c :: cs)

private def exponent : List Char → Bool
  | 'e' :: ds | 'E' :: ds => nonemptyDigits ds
  | _ => false

private def based (base : Radix) (big : Bool) (ds : List Char) : Option Shape :=
  if ds.all alnum then some (.integer base big ds) else none

private def hexValue (c : Char) : Option Nat :=
  if decimal c then some (c.toNat - 48)
  else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 87)
  else if 'A' ≤ c && c ≤ 'F' then some (c.toNat - 55)
  else none

/-- A Unicode escape denoting an ASCII IdentifierStart cannot replace
    the underscore separator or part of a numeric base prefix. -/
private def escapedStart : List Char → Bool
  | '\\' :: 'u' :: '0' :: '0' :: a :: b :: rest =>
    match hexValue a, hexValue b with
    | some x, some y =>
      let c := Char.ofNat (x * 16 + y)
      (letter c || c == '_' || c == '$') && rest.all alnum
    | _, _ => false
  | _ => false

private def misplacedPrefix (whole rest : List Char) : Bool :=
  !canonical whole && plain whole && rest.all alnum &&
    rest.head?.any (fun c => c == 'b' || c == 'B' || c == 'o' || c == 'O' ||
      c == 'x' || c == 'X')

/-- No dot after a nondecimal integer, a BigInt or a possible legacy
    integer is treated as a decimal point. Such a dot can start a property.
    Multiple dots, intervening whitespace and unrecognized tails are excluded. -/
def project (big : Bool) : List Char → Option Shape
  | '0' :: 'b' :: ds | '0' :: 'B' :: ds => based .binary big ds
  | '0' :: 'o' :: ds | '0' :: 'O' :: ds => based .octal big ds
  | '0' :: 'x' :: ds | '0' :: 'X' :: ds => based .hex big ds
  | raw =>
    let (whole, tail) := splitRun raw
    match tail with
    | [] => if whole.isEmpty then none else some (.integer .decimal big whole)
    | '.' :: rest =>
      let (frac, suffix) := splitRun rest
      if canonical whole && plain whole && (!whole.isEmpty || !frac.isEmpty) &&
          (suffix.isEmpty || exponent suffix)
      then some (.fraction (!whole.isEmpty) big frac)
      else none
    | _ =>
      if nonemptyDigits whole && exponent tail then some (.exponent big)
      else if (nonemptyDigits whole && escapedStart tail) || misplacedPrefix whole tail then
        some .adjacentIdentifier
      else none

def classify (raw : List Char) : Option Shape :=
  match raw.reverse with
  | 'n' :: rev => project true rev.reverse
  | _ => project false raw

private def inSuffix (raw : List Char) : Option Shape :=
  match raw.reverse with
  | 'n' :: 'i' :: rev =>
    if nonemptyDigits rev then some .adjacentIdentifier else none
  | _ => none

private def notSpace : T → Bool
  | .space => false
  | _ => true

private def barrier : T → Bool
  | .barrier => true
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
    if s == "$DONOTEVALUATE" then rest.dropWhile barrier else ts
  | _ => ts

private def simpleName (s : String) : Bool :=
  match bytes s with
  | [c] => letter c
  | _ => false

private def decl (ts : List T) : List T :=
  match ts with
  | .word kw :: .word name :: .semi :: rest =>
    if kw == "var" && simpleName name then rest.dropWhile barrier else ts
  | _ => ts

private def priorWrite (ts : List T) : List T :=
  match ts with
  | .word name :: .equal :: .candidate ('0' :: 'x' :: ds) :: .semi :: rest =>
    if simpleName name && !ds.isEmpty && ds.all (digit .hex)
    then rest.dropWhile barrier else ts
  | _ => ts

/-- The complete expression must end at a semicolon or the end of the
    source. The selected violations are lexical and survive insertion of
    a semicolon at that final boundary. -/
def isolate (strict : Bool) (ts : List T) : Option (List T) := do
  let rest ← directive strict (ts.filter notSpace)
  let stmt := priorWrite (decl (sentinel (rest.dropWhile barrier)))
  match stmt.reverse.dropWhile barrier with
  | .semi :: rev => return rev.reverse
  | rev => return rev.reverse

def recognize : List T → Option Shape
  | [.candidate raw] => classify raw
  | [.candidate raw, .lb, .rb] => inSuffix raw
  | [.word name, .equal, .candidate raw] =>
    if simpleName name then classify raw else none
  | [.word kw, .word name, .equal, .candidate raw] =>
    if kw == "var" && simpleName name then classify raw else none
  | _ => none

def inspect (strict : Bool) (text : String) : Option Shape := do
  let ts ← lex (effective strict text)
  let body ← isolate strict ts
  recognize body

def check (strict : Bool) (text : String) : Option NumericReason :=
  (inspect strict text).bind (violation strict)

def rejects (strict : Bool) (text : String) : Bool := (check strict text).isSome

/-- The whole variant is lexed. A numeric candidate is explicitly identified
    before applying the independent necessary digit and suffix grammar. -/
def Isolated (strict : Bool) (text : String) (shape : Shape) : Prop :=
  let data := bytes (effective strict text)
  ascii data = true ∧ ∃ ts body, Scanned data ts ∧ isolate strict ts = some body ∧
    recognize body = some shape

def SyntaxError (strict : Bool) (text : String) : Prop :=
  ∃ shape, Isolated strict text shape ∧ ¬ Permitted strict shape

theorem inspect_sound {strict text shape} (h : inspect strict text = some shape) :
    Isolated strict text shape := by
  unfold inspect at h
  cases step : lex (effective strict text) with
  | none => rw [step] at h; cases h
  | some ts =>
    rw [step] at h
    change (isolate strict ts).bind recognize = some shape at h
    cases iso : isolate strict ts with
    | none => rw [iso] at h; cases h
    | some body =>
      rw [iso] at h
      obtain ⟨small, scanned⟩ := lex_sound step
      exact ⟨small, ts, body, scanned, iso, h⟩

theorem explains {strict text reason} (h : check strict text = some reason) :
    ∃ shape, Isolated strict text shape ∧ violation strict shape = some reason := by
  unfold check at h
  cases parsed : inspect strict text with
  | none => rw [parsed] at h; cases h
  | some shape =>
    rw [parsed] at h
    exact ⟨shape, inspect_sound parsed, h⟩

theorem sound {strict text reason} (h : check strict text = some reason) :
    SyntaxError strict text := by
  obtain ⟨shape, isolated, invalid⟩ := explains h
  exact ⟨shape, isolated, violation_sound invalid⟩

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
  obtain ⟨shape, isolated, violation⟩ := bad
  intro script
  exact violation (necessary strict text shape script isolated)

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

theorem Isolated.unique {strict text left right}
    (a : Isolated strict text left) (b : Isolated strict text right) : left = right := by
  obtain ⟨_, ts, body, lex, iso, view⟩ := a
  obtain ⟨_, ts', body', lex', iso', view'⟩ := b
  cases lex.deterministic lex'
  rw [iso] at iso'
  cases iso'
  rw [view] at view'
  cases view'
  rfl

/-- A positive derivation of an admitted numeric form rules out this local
    violation. The input may still fall outside a larger Script semantics. -/
theorem control {strict text shape} (seen : inspect strict text = some shape)
    (ok : Permitted strict shape) : ¬ SyntaxError strict text := by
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

theorem Isolated.strict {text shape} (raw : Isolated false text shape) :
    Isolated true text shape := by
  obtain ⟨small, ts, lhs, scan, frame, spelling⟩ := raw
  change ascii (bytes text) = true at small
  change Scanned (bytes text) ts at scan
  unfold Isolated
  rw [show effective true text = "\"use strict\";\n" ++ text from rfl, bytes_directive]
  refine ⟨?_, .directive :: .semi :: .barrier :: ts, lhs, scan.strict, ?_, spelling⟩
  · exact small
  · exact (isolate_strict ts).trans frame

theorem SyntaxError.strict {text} (raw : SyntaxError false text) : SyntaxError true text := by
  obtain ⟨shape, iso, bad⟩ := raw
  exact ⟨shape, iso.strict, fun h => bad h.sloppy⟩

theorem both {text reason} (h : check false text = some reason) :
    SyntaxError false text ∧ SyntaxError true text := by
  have raw := sound h
  exact ⟨raw, raw.strict⟩

theorem rejects_both {text} (h : rejects false text = true) :
    SyntaxError false text ∧ SyntaxError true text := by
  have raw := rejects_sound h
  exact ⟨raw, raw.strict⟩

end JsProof.Test262.Negative.Numerics
