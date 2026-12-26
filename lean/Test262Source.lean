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

def headerOK (header : String) : Bool := trivia .gap (bytes header)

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
