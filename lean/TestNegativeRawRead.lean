import TestNegativeRawGrammar
import TextValue

/-!
Read a whole raw Script without a harness, synthetic directive or assumed
metadata comment. A real hashbang consumes its first line even when the
line contains an apparent opening block comment. Only the complete,
small statement sequences below produce an observation.
-/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Negative.RawErrors

abbrev Input := List Char

/-- The line terminator is not part of the hashbang. -/
def lineEnd : Input → Input
  | [] => []
  | c :: cs => if Header.separator c cs then c :: cs else lineEnd cs

inductive FirstLine : Input → Input → Prop where
  | empty : FirstLine [] []
  | stop : Header.separator c cs = true → FirstLine (c :: cs) (c :: cs)
  | skip : Header.separator c cs = false → FirstLine cs rest → FirstLine (c :: cs) rest

theorem lineEnd_iff {cs rest} : lineEnd cs = rest ↔ FirstLine cs rest := by
  constructor
  · intro h; cases h
    induction cs with
    | nil => exact .empty
    | cons c cs ih =>
      rw [lineEnd]
      cases sep : Header.separator c cs with
      | true => exact .stop sep
      | false => exact .skip sep ih
  · intro h
    induction h with
    | empty => rfl
    | stop yes => rw [lineEnd, yes]; rfl
    | skip no _ ih => rw [lineEnd, no]; exact ih

theorem FirstLine.suffix {cs rest} (h : FirstLine cs rest) : Suffix cs rest := by
  induction h with
  | empty | stop _ => exact .same
  | skip _ _ ih => exact .skip ih

private def afterLine (raw : Input) : Input :=
  match lineEnd raw with
  | a :: b :: c :: rest =>
    if a.toNat == 226 then rest else a :: b :: c :: rest
  | xs => xs

def start : Input → Bool × Input
  | '#' :: '!' :: cs => (true, afterLine cs)
  | cs => (false, cs)

theorem start_literal (cs : Input) :
    (start ('#' :: '!' :: cs)).1 = true := by rfl

theorem start_iff {raw} : (start raw).1 = true ↔ ∃ cs, raw = '#' :: '!' :: cs := by
  constructor
  · intro h
    unfold start at h
    split at h
    · exact ⟨_, rfl⟩
    · cases h
  · rintro ⟨cs, rfl⟩; rfl

private def mark (expected : Char) : Input → Option (Spelling × Input)
  | '\\' :: 'x' :: a :: b :: rest => do
    guard (16 * (← Names.hex a) + (← Names.hex b) = expected.toNat)
    return (.hex, rest)
  | '\\' :: '0' :: '4' :: d :: rest => do
    guard (d = '1' ∨ d = '3')
    guard (32 + (← Names.hex d) = expected.toNat)
    return (.octal, rest)
  | '\\' :: cs => do
    let (code, tail) ← Names.escape cs
    guard (code = expected.toNat)
    return (.unicode, tail.rest)
  | c :: cs => if c = expected then some (.literal, cs) else none
  | _ => none

def marker (raw : Input) : Option (Spelling × Spelling × Input) := do
  let (h, cs) ← mark '#' raw
  let (b, tail) ← mark '!' cs
  return (h, b, tail)

theorem literal_marker (cs : Input) :
    marker ('#' :: '!' :: cs) = some (.literal, .literal, cs) := by rfl

private def quoted (cs : Input) : Option Input := do
  let q :: tail := Header.trim cs | none
  guard (q = '\'' ∨ q = '"')
  let (_, rest) ← JsProof.Values.Text.quoted q tail
  return rest

private def throwString (raw : Input) : Option Input := do
  let expr ← Scopes.keyword "throw" raw
  guard (!Scopes.lineBreak expr)
  Scopes.punct ";" (← quoted expr)

/-- A line break alone would not establish ASI before an arbitrary expression.
    Here the next phase accepts only another quote, a throw statement,
    a literal marker or a bare identifier beginning a simple statement. -/
private def directive (raw : Input) : Option (Directive × Input) := do
  let cs := Header.trim raw
  let rest ← quoted cs
  let strict := (Header.takeText "\"use strict\"" cs).isSome ||
    (Header.takeText "'use strict'" cs).isSome
  let kind := if strict then Directive.useStrict else .other
  match Header.trim rest with
  | ';' :: more => some (kind, more)
  | _ => if Scopes.lineBreak rest then some (kind, rest) else none

def prologue : Nat → Input → List Directive × Input
  | 0, raw => ([], raw)
  | n + 1, raw =>
    match directive raw with
    | none => ([], raw)
    | some (d, cs) =>
      let more := prologue n cs
      (d :: more.1, more.2)

private def exhausted (raw : Input) : Bool := (Header.trim raw).isEmpty

private def endThrow (raw : Input) : Bool :=
  exhausted ((throwString raw).getD raw)

private def preamble (size : Nat) (raw : Input) : Option Claim := do
  let cs := Header.trim raw
  let (hash, bang, tail) ← marker cs
  guard (endThrow tail)
  return .hashbang ⟨size - cs.length, hash, bang⟩

private def endingWords : Nat → Input → Bool
  | 0, _ => false
  | n + 1, raw =>
    match Header.takeText "*/" (Header.trim raw) with
    | some rest => exhausted rest
    | none =>
      match Scopes.ident raw with
      | some (_, cs) => endingWords n cs
      | none => false

private def prose (cs : Input) : Option Claim := do
  let (x, tail) ← Scopes.ident cs
  let (y, more) ← Scopes.ident tail
  guard (endingWords 24 more)
  return .adjacent ⟨x, y, Scopes.lineBreak tail⟩

private def assignment (ds : List Directive) (raw : Input) : Option Claim := do
  let (first, cs) ← Scopes.ident raw
  let (name, role, tail) ← if first.raw "var" then do
    let (name, tail) ← Scopes.ident cs
    pure (name, Names.Role.binding, tail)
  else pure (first, Names.Role.write, cs)
  let init ← Scopes.punct "=" tail
  let more ← Scopes.number init
  guard (Header.ends more)
  return .name ds ⟨role, name⟩

/-- All successful branches require the rest of the input to be complete.
    The diagnostic offset is the number of bytes already consumed. -/
def body (size : Nat) (initial : Bool) (raw : Input) : Option Claim := do
  let (ds, cs) := prologue 12 raw
  if let some q := preamble size cs then return q
  if let some tail := Scopes.punct ";" cs then return ← preamble size tail
  let tail := (throwString cs).getD cs
  if let some q := assignment ds tail then return q
  if let some q := prose tail then return q
  guard (initial && exhausted tail)
  return .hashbang ⟨0, .literal, .literal⟩

def inspect (raw : String) : Option Claim :=
  let data := bytes raw
  let frame := start data
  body data.length frame.1 frame.2

def Isolated (raw : String) (q : Claim) : Prop :=
  ∃ initial tail, start (bytes raw) = (initial, tail) ∧
    body (bytes raw).length initial tail = some q

theorem inspect_iff {raw q} : inspect raw = some q ↔ Isolated raw q := by
  constructor
  · intro h
    exact ⟨_, _, rfl, h⟩
  · rintro ⟨initial, tail, eq, parsed⟩
    unfold inspect
    dsimp only
    rw [eq]
    exact parsed

theorem Isolated.firstLine {cs raw q} (iso : Isolated raw q)
    (initial : bytes raw = '#' :: '!' :: cs) :
    FirstLine cs (lineEnd cs) ∧ Suffix (bytes raw) (lineEnd cs) ∧
    body (bytes raw).length true (afterLine cs) = some q := by
  have read := inspect_iff.mpr iso
  have line := lineEnd_iff.mp (rfl : lineEnd cs = lineEnd cs)
  unfold inspect at read
  rw [initial] at read ⊢
  exact ⟨line, .skip (.skip line.suffix), read⟩

theorem Isolated.unique {raw p q} (a : Isolated raw p) (b : Isolated raw q) : p = q :=
  Option.some.inj ((inspect_iff.mpr a).symm.trans (inspect_iff.mpr b))

end JsProof.Test262.Negative.RawErrors
