import Test262EntryFailureSyntax

set_option backward.match.sparseCases false
namespace JsProof.Test262.EntryFailure
open DescriptorScripts.Parser (Reader Tokens)
open DescriptorScripts (localName)
abbrev lexAll := SearchScripts.lexAll

def fresh (names : List String) : Bool :=
  match names with
  | [] => true
  | x::xs => localName x && !xs.contains x && fresh xs

def evidence : Reader (Option Values.Text)
  | .word "assert" :: .dot :: .word "sameValue" :: .lp :: .word "typeof" ::
    .word "Object" :: .dot :: .word "fromEntries" :: .comma :: .text expected ::
    .rp :: .semi :: ts => some (some expected,ts)
  | ts => some (none,ts)

def asserted (outer : Option String) : Tokens → Option (Option Bool)
  | [] => some none
  | .word "assert" :: .lp :: rest => do
    let (positive,tail) := match rest with
      | .bang :: xs => (false,xs)
      | xs => (true,xs)
    let .word x :: more := tail | none
    guard (some x == outer)
    match more with
    | [.rp,.semi] | [.comma,.text _,.rp,.semi] => return some positive
    | _ => none
  | _ => none

def declaration : Reader (Option String)
  | .word "function" :: .word x :: .lp :: .rp :: .lc :: .rc :: ts => some (some x,ts)
  | ts => some (none,ts)

def variableName : Reader (Option String)
  | .word "var" :: .word x :: .gt :: .word "false" :: .semi :: ts => some (some x,ts)
  | ts => some (none,ts)

def reader (ts : Tokens) : Option Code := do
  let (errorType,stage) ← declaration ts
  let (outer,.word "var" :: .word variableRef :: .gt :: .lc :: .lb ::
    .word "Symbol" :: .dot :: .word "iterator" :: .rb :: .colon :: .word "function" ::
    .lp :: .rp :: .lc :: factory) ← variableName stage | none
  let (inner,.word "return" :: .lc :: .word "next" :: .colon :: step) ← variableName factory | none
  guard (fresh (variableRef :: (errorType.toList ++ outer.toList ++ inner.toList)))
  let (next,.comma :: .word "return" :: .colon :: closing) ← readNext errorType inner step | none
  let (onReturn,finish) ← readClose outer closing
  let .semi :: .rc :: source ← closeObject finish | none
  let .semi :: checks ← closeObject source | none
  let (api,.word "assert" :: .dot :: .word "throws" :: .lp :: .word ex ::
    .comma :: .word "function" :: .lp :: .rp :: .lc :: .word "Object" :: .dot ::
    .word "fromEntries" :: .lp :: .word receiver :: .rp :: .semi :: .rc ::
    .rp :: .semi :: tail) ← evidence checks | none
  guard (receiver == variableRef)
  let expected ← if ex == "TypeError" then some Expected.typeError
      else if some ex == errorType then some .custom else none
  return ⟨next,inner.isSome,onReturn,api,expected,← asserted outer tail⟩

def restricted : Lex.Tokens → Bool
  | ⟨.word "throw",_,_⟩ :: ⟨_,_,true⟩ :: _
  | ⟨.word "return",_,_⟩ :: ⟨_,_,true⟩ :: _ => false
  | _::ts => restricted ts
  | [] => true

def parse (ts : Lex.Tokens) : Option (List Code) := do
  guard (restricted ts)
  return [← reader (ts.map Lex.Token.kind)]

theorem parsed (ok : parse ts = some p) :
    restricted ts = true ∧ ∃ c, reader (ts.map Lex.Token.kind) = some c ∧ p = [c] := by
  obtain ⟨boundary,more⟩ := DescriptorScripts.guard_then.mp ok
  obtain ⟨c,read,done⟩ := Objects.Assign.bind_some_iff.mp more
  cases done
  exact ⟨boundary,c,read,rfl⟩

end JsProof.Test262.EntryFailure
