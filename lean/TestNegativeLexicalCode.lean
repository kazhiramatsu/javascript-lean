import TestNegativeLexicalGrammar

/-!
Unicode escapes retain their lexical position. A physical gap after var
places the next code point in an initial position, whereas var immediately
followed by an escape has an IdentifierPart. Punctuation cannot be
introduced by an escaped code point.
-/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Negative.LexicalErrors

private def digit (c : Char) := '0' ≤ c && c ≤ '9'

/-- Only a short identifier, assignment, decimal or escape sequence can
    follow the code point under inspection. -/
private def finishName : Nat → Input → Bool
  | 0, _ => false
  | n + 1, raw =>
    match Header.trim raw with
    | [] => true
    | ';' :: tail => (Header.trim tail).isEmpty
    | '\\' :: cs =>
      match Names.escape cs with
      | some (_, tail) => finishName n tail.rest
      | none => false
    | c :: cs =>
      if asciiCode .rest c.toNat || decide (c = '=') then finishName n cs else false

private def braceDigits : Nat → Input → Option (Input × Input)
  | _, '}' :: cs => some ([], cs)
  | k + 1, c :: cs => do
    guard ((Names.hex c).isSome || decide (c = '_'))
    let (ds, tail) ← braceDigits k cs
    return (c :: ds, tail)
  | _, _ => none

private def escaped (slot : Slot) (cs : Input) : Option Claim := do
  if let some (cp, tail) := Names.escape cs then
    guard (finishName 48 tail.rest)
    return .identifier slot cp
  let 'u' :: '{' :: body := cs | none
  let (ds, tail) ← braceDigits 16 body
  guard (finishName 48 tail)
  return .literal ⟨.quoted, .braced ds true⟩

/-- Match the physical UTF-8 encodings of two non-identifier code points.
    Raw whitespace must never be classified as an escaped identifier. -/
def physical : Input → Option (Nat × Input)
  | a :: b :: c :: rest =>
    if a.toNat == 0xe1 && b.toNat == 0xa0 && c.toNat == 0x8e then some (0x180e, rest)
    else if a.toNat == 0xe2 && b.toNat == 0xb8 && c.toNat == 0xaf then some (0x2e2f, rest)
    else none
  | _ => none

theorem direct_mvs : physical (bytes "\u180e") = some (0x180e, []) := by rfl
theorem direct_tilde : physical (bytes "\u2e2f") = some (0x2e2f, []) := by rfl

def codeAt (slot : Slot) : Input → Option Claim
  | '\\' :: rest => escaped slot rest
  | cs => do
    let (cp, tail) ← physical cs
    guard (finishName 48 tail)
    return .identifier slot cp

private def throughName (cs : Input) : Option Claim := do
  match cs with
  | [] => none
  | c :: tail =>
    if asciiStart c.toNat then codeAt .rest (tail.dropWhile fun x => asciiCode .rest x.toNat)
    else if digit c then codeAt .first (tail.dropWhile digit)
    else codeAt .first cs

private def afterVar (cs : Input) : Option Claim := do
  let rest ← Header.takeText "var" cs
  let next := Header.trim rest
  guard (next.length < rest.length)
  throughName next

private def afterAssign (cs : Input) : Option Claim := do
  let (_, rest) ← Scopes.ident cs
  let value ← Scopes.number (← Scopes.punct "=" rest)
  let more ← Scopes.punct ";" value
  throughName (Header.trim more)

def identifier (cs : Input) : Option Claim :=
  throughName cs <|> afterVar cs <|> afterAssign cs

theorem escaped_part : identifier (bytes "var\\u200D;") =
    some (.identifier .rest 0x200d) := by rfl

theorem escaped_initial : identifier (bytes "var \\u200D;") =
    some (.identifier .first 0x200d) := by rfl

end JsProof.Test262.Negative.LexicalErrors
