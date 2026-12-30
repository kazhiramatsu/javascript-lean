import Test262DirectiveCall

/-!
Only the initial run of string expression statements contributes to
strictness. Later runs remain in the certificate behind explicit barriers.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.Directive
open JsProof.Values (Text)
open JsProof.Objects
open JsProof.Test262.Runtime (Lexeme)
open WhiteLex (Tokens Token string take different)

abbrev lex := WhiteLex.lex

def declaration (name : String) (ts : Tokens) :=
  take [.word "function",.word name,.lp,.rp,.lc] ts

def compareToken : Tokens → Option (Bool × Tokens)
  | ⟨.same,_,_⟩::ts => some (true,ts)
  | ⟨token,_,_⟩::ts => if token = different then some (false,ts) else none
  | _ => none

def afterBarrier (ts : Tokens) : Option (Body × Tokens) := do
  let t ← take [.semi] ts <|> take [.word "var",.word "x",.semi] ts
  let (late,t) ← leading t
  return (.other::late,t)

def receiver (ts : Tokens) : Option Program := do
  let (head,t) ← leading (← declaration "foo" ts)
  let (tail,t) ← afterBarrier t <|> some ([],t)
  let t ← continuation (← take [.word "return"] t)
  let (eq,t) ← compareToken (← take [.lp,.word "this"] t)
  let [] ← take [.word "undefined",.rp,.semi,.rc,.word "assert",.lp,.word "foo",.dot,
    .word "call",.lp,.word "undefined",.rp,.rp,.semi] t | none
  return .receiver (head ++ tail) eq

def assignment (name : String) (ts : Tokens) : Option (Nat × Tokens) := do
  let ⟨.number n,_,_⟩::t ← take [.word name,.eq] ts | none
  return (n,← take [.semi] t)

def variableStatement (name : String) (ts : Tokens) : Option (Nat × Tokens) := do
  assignment name (← take [.word "var"] ts)

def assertValue (name : String) (ts : Tokens) : Option Tokens :=
  take [.word "assert",.dot,.word "sameValue",.lp,.word name,.comma] ts

def checkedNumber (name : String) (ts : Tokens) : Option (Nat × Tokens) := do
  let ⟨.number n,_,_⟩::t ← assertValue name ts | none
  return (n,← textMessage t)

def bindings (ts : Tokens) : Option Program := do
  let (head,t) ← leading (← declaration "testcase" ts)
  let (prev,source,t) ← match variableStatement "interface" t with
    | none => pure (none,head,t)
    | some (k,r) => do
      let (late,t) ← leading r
      pure (some k,head ++ (.other::late),t)
  let (n,t) ← variableStatement "public" t
  let (middle,t) ← leading t
  let (claim,t) ← checkedNumber "public" t
  let (priorClaim,t) ← match prev with
    | some _ => do
      let (k,r) ← checkedNumber "interface" t
      pure (some k,r)
    | none => pure (none,t)
  let (late,t) ← leading t
  let [] ← take [.rc,.word "testcase",.lp,.rp,.semi] t | none
  return .bindings (source ++ (.other :: middle) ++ (.other :: late)) prev priorClaim n claim

def parse (ts : Tokens) : Option Program := receiver ts <|> bindings ts

end JsProof.Test262.Directive
