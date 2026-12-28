import Test262ForOfResizeChecks

/-!
The profile distinguishes the constructor helper, which allocates
between tests, from a shared read-only buffer. The tokens for division,
remainder, and less-than cannot originate from an IdentifierName.
Comments stay with the common lexical scanner.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ForOf.Resize
open JsProof.Test262.Runtime (Lexeme)
open AsyncFromSync (take tight)
open JsProof.Test262.Runtime.Lex (Part)

def piece (line : Bool) : Char → List Char → Option (Part × List Char)
  | '/', '/' :: cs => Runtime.Lex.read false line '/' ('/' :: cs)
  | '/', '*' :: cs => Runtime.Lex.read false line '/' ('*' :: cs)
  | '/', '=' :: _ | '<', '=' :: _ | '<', '<' :: _ | '<', '!' :: _ | '%', '=' :: _ => none
  | '/', cs => some (.symbol (.word "/"),cs)
  | '<', cs => some (.symbol (.word "<"),cs)
  | '%', cs => some (.symbol (.word "%"),cs)
  | c,cs => Runtime.Lex.read false line c cs

def scan : Nat → Bool → List Char → Option Tokens
  | 0,_,_ => none
  | _+1,_,[] => some []
  | n+1,line,c :: cs => do
    let (p,tail) ← piece line c cs
    let more ← scan n p.after tail
    pure (p.emit line more)

def lex (body : String) : JsProof.Result Tokens :=
  let cs := bytes body
  match scan (cs.length+1) false cs with
  | some tokens => .ok tokens
  | none => JsProof.reject "for-of-resize" "unsupported buffer iteration token"

def allocate : List Lexeme :=
  [.word "const",.word "rab",.eq,.word "CreateResizableArrayBuffer",.lp,
   .word "buffer_byte_length",.comma,.number 2,.star,.word "buffer_byte_length",.rp,.semi]

def width : List Lexeme := [.word "ctor",.dot,.word "BYTES_PER_ELEMENT"]

def write (helper : Bool) (ts : Tokens) : Option Tokens := do
  let ts ← take [.word "let",.word "ta_write",.eq,.word "new",.word "ctor",.lp,
    .word "rab",.rp,.semi,.word "for",.lp,.word "let",.word "i",.eq,.number 0,
    .semi,.word "i",.word "<"] ts
  let limit := if helper then [.word "buffer_byte_length",.word "/"] ++ width
    else [.word "no_elements"]
  take (limit ++ [.semi,.increment,.word "i",.rp,.lc,.word "ta_write",.lb,.word "i",
    .rb,.eq,.word "MayNeedBigInt",.lp,.word "ta_write",.comma,.word "i",.word "%",
    .number 128,.rp,.semi,.rc]) ts

def collect (ts : Tokens) : Option Tokens := do
  let ts ← take [.word "function",.word "CollectValues",.lp,.word "ta",.rp,.lc,
    .word "let",.word "values",.eq,.lb,.rb,.semi,
    .word "for",.lp,.word "const",.word "value",.word "of",.word "ta",.rp,.lc,
    .word "values",.dot,.word "push",.lp,.word "Number",.lp,.word "value",.rp,.rp,
    .semi,.rc,.word "return"] ts
  take [.word "values",.semi,.rc] (← tight ts)

def fresh (ts : Tokens) : Option Tokens := do
  let ts ← take ([.word "function",.word "CreateRab",.lp,.word "buffer_byte_length",
    .comma,.word "ctor",.rp,.lc] ++ allocate) ts
  let ts ← take [.word "return"] (← write true ts)
  take [.word "rab",.semi,.rc] (← tight ts)

def prelude (ts : Tokens) : Option (Bool × Tokens) := do
  let (each,ts) ← match fresh ts with
    | some ts => some (true,ts)
    | none => do pure (false,← collect ts)
  let ts ← take ([.word "for",.lp,.word "let",.word "ctor",.word "of",.word "ctors",
    .rp,.lc,.word "const",.word "no_elements",.eq,.number 10,.semi,
    .word "const",.word "offset",.eq,.number 2,.semi,
    .word "const",.word "buffer_byte_length",.eq,.word "no_elements",.star] ++
    width ++ [.semi]) ts
  let ts ← if each then some ts else take allocate ts
  let ts ← take ([.word "const",.word "byte_offset",.eq,.word "offset",.star] ++
    width ++ [.semi]) ts
  if each then pure (true,ts) else pure (false,← write false ts)

end JsProof.Test262.ForOf.Resize
