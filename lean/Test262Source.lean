import ValueSource

/-! Only a complete prefix of whitespace and closed comments may precede
the tokenized script. A line comment cannot swallow the first assertion.
The strict Test262 variant inserts the prescribed text at byte zero. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262

def script (strict : Bool) (source : String) : String :=
  if strict then "\"use strict\";\n" ++ source else source

private inductive State where
  | gap | slash | line | block | star

private def trivia : State → List Char → Bool
  | .gap, [] => true
  | _, [] => false
  | .gap, c :: cs =>
    if whitespace c then trivia .gap cs
    else if c = '/' then trivia .slash cs else false
  | .slash, c :: cs =>
    if c = '/' then trivia .line cs
    else if c = '*' then trivia .block cs else false
  | .line, c :: cs =>
    if c = '\r' ∨ c = '\n' then trivia .gap cs
    -- Both U+2028 and U+2029 start with E2 in UTF-8. Decline the
    -- entire class here rather than miss a possible line terminator.
    else if c.toNat = 0xe2 then false else trivia .line cs
  | .block, c :: cs => trivia (if c = '*' then .star else .block) cs
  | .star, c :: cs =>
    trivia (if c = '/' then .gap else if c = '*' then .star else .block) cs

-- The fast path reads the same UTF-8 bytes without constructing a
-- Char for each one. Keep the character grammar as the specification.
private def scanHeader : State → List UInt8 → Bool
  | .gap, [] => true
  | _, [] => false
  | .gap, b :: bs =>
    let n := b.toNat
    if decide (n = 32) || decide (n = 9) || decide (n = 10) || decide (n = 13)
      then scanHeader .gap bs
    else if n = 47 then scanHeader .slash bs else false
  | .slash, b :: bs =>
    if b.toNat = 47 then scanHeader .line bs
    else if b.toNat = 42 then scanHeader .block bs else false
  | .line, b :: bs =>
    if b.toNat = 13 ∨ b.toNat = 10 then scanHeader .gap bs
    else if b.toNat = 0xe2 then false else scanHeader .line bs
  | .block, b :: bs => scanHeader (if b.toNat = 42 then .star else .block) bs
  | .star, b :: bs =>
    scanHeader (if b.toNat = 47 then .gap else if b.toNat = 42 then .star else .block) bs

private theorem rawByte (b : UInt8) : (Char.ofNat b.toNat).toNat = b.toNat := by
  have eq : (Char.ofUInt8 b).toNat = b.toNat := rfl
  rw [← eq,Char.ofNat_toNat]

private theorem matchesByte (b : UInt8) (c : Char) :
    (Char.ofNat b.toNat = c) = (b.toNat = c.toNat) := by
  rw [← Char.toNat_inj,rawByte]

private theorem spaceByte (b : UInt8) : whitespace (Char.ofNat b.toNat) =
    (decide (b.toNat = 32) || decide (b.toNat = 9) ||
      decide (b.toNat = 10) || decide (b.toNat = 13)) := by
  change (decide (Char.ofNat b.toNat = ' ') || decide (Char.ofNat b.toNat = '\t') ||
    decide (Char.ofNat b.toNat = '\n') || decide (Char.ofNat b.toNat = '\r')) = _
  simp only [matchesByte]
  rfl

private theorem scanHeader_eq (s : State) (xs : List UInt8) :
    scanHeader s xs = trivia s (xs.map fun b => Char.ofNat b.toNat) := by
  induction xs generalizing s with
  | nil => cases s <;> rfl
  | cons b bs ih =>
    cases s <;> simp only [List.map_cons,scanHeader,trivia,spaceByte,matchesByte,rawByte,ih] <;> rfl

def headerOK (header : String) : Bool := scanHeader .gap header.toByteArray.data.toList

def headerGrammar (header : String) : Bool := trivia .gap (bytes header)

theorem headerOK_eq (header : String) : headerOK header = headerGrammar header :=
  scanHeader_eq .gap _

-- Binding is to the *effective* source, including the exact strict prologue.
-- Every token after the comments is consumed by the selected proof profile.
def LexedWith {α : Type} (lexer : String → Result α) (strict : Bool)
    (effective : String) (ts : α) : Prop :=
  ∃ header body, effective = script strict (header ++ body) ∧
    headerOK header = true ∧ lexer body = .ok ts

theorem lexedWith {α : Type} (lexer : String → Result α)
    {src header body : String} {ts : α}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokenized : lexer body = .ok ts) (strict : Bool) :
    LexedWith lexer strict (script strict src) ts :=
  ⟨header, body, congrArg (script strict) bind, comment, tokenized⟩

abbrev Lexed := LexedWith Values.Source.lexAll

theorem lexed {src header body : String} {ts : Values.Source.Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokenized : Values.Source.lexAll body = .ok ts) (strict : Bool) :
    Lexed strict (script strict src) ts :=
  lexedWith Values.Source.lexAll bind comment tokenized strict

end JsProof.Test262
