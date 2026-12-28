import Test262TryCatchCheck
import Test262ClassicForLabelRead
import Test262ParameterScopeRead

/-!
Read all tokens, including the messages on bare assertions. The parser admits abstract equality only on two positive numeric tokens. Newlines on restricted productions are rejected even inside block comments.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TryCatch
open AsyncFromSync (Tokens take start finish numberToken textToken)
open JsProof.Values (Datum)
open JsProof.Test262.Runtime (Lexeme)
abbrev lex := ClassicForLabel.lex
abbrev Reader (α : Type) := Tokens → Option (α × Tokens)
abbrev literal := ParameterScope.Read.literal

def throwErrorValue (name : String) (ts : Tokens) := do
  take [.word "new",.word name,.lp,.rp,.semi,.rc] (← start "throw" ts)

def raise (hasObject : Bool) (ts : Tokens) := do
  let ts ← take [.word "try",.lc] ts
  if hasObject then
    take [.word "o",.semi,.rc] (← start "throw" ts)
  else throwErrorValue "Error" ts

def assertSame (ts : Tokens) := take [.word "assert",.dot,.word "sameValue",.lp] ts

def assertTrue (name : String) (ts : Tokens) := do
  let (_,ts) ← textToken (← take [.word "assert",.lp,.word name,.comma] ts)
  take [.rp,.semi] ts

def throws (name : String) (ts : Tokens) :=
  take [.word "assert",.dot,.word "throws",.lp,.word name,.comma,.word "function",.lp,.rp,.lc] ts

def payload (ts : Tokens) := take [.word "var",.word "o",.eq,.lc,.word "foo",.colon] ts

def seed : Reader Seed := fun ts => do
  if let some ts := payload ts then
    if let some ts := take [.word "function",.lp,.rp,.lc] ts then
      let (v,ts) ← literal (← start "return" ts)
      return (.method v,← take [.semi,.rc,.rc,.semi] ts)
    let (v,ts) ← literal ts
    return (.data v,← take [.rc,.semi] ts)
  pure (.error,ts)

def rhs : Reader Initializer := fun ts => do
  let ts ← take [.word "catch",.lp,.word "e",.rp,.lc,.word "var",.word "foo"] ts
  if let some ts := take [.semi,.rc] ts then return (.none,ts)
  let ts ← take [.eq] ts
  if let some ts := take [.word "function",.lp,.rp,.lc,.rc,.semi,.rc] ts then
    return (.emptyFunction,ts)
  let (x,ts) ← literal ts
  pure (.value x,← take [.semi,.rc] ts)

def requested (obj : Bool) : Reader ReadBack := fun ts => do
  let ts ← assertSame ts
  if let some ts := take [.word "foo",.comma] ts then return (.binding,ts)
  if let some ts := take [.word "foo",.lp,.rp,.comma] ts then return (.call,ts)
  guard obj
  pure (.member,← take [.word "o",.dot,.word "foo",.comma] ts)

def declaration (ts : Tokens) : Option Program := do
  let (q,ts) ← seed ts
  let obj := match q with | .error => false | _ => true
  let (v,ts) ← rhs (← raise obj ts)
  let (test,ts) ← requested obj ts
  let (expected,ts) ← literal ts
  let [] ← take [.rp,.semi] ts | none
  pure (.declaration ⟨q,v,test,expected⟩)

def escape (ts : Tokens) : Option Program := do
  let (x,ts) ← numberToken (← payload ts)
  let ts ← take [.rc,.semi,.word "var",.word "catchAccessed",.eq,.word "false",.semi] ts
  let ts ← take [.word "catch",.lp,.word "expObj",.rp,.lc,.word "catchAccessed",.eq,
    .lp,.word "expObj",.dot,.word "foo",.word "=="] (← raise true ts)
  let (y,ts) ← numberToken ts
  let ts ← assertTrue "catchAccessed" (← take [.rp,.semi,.rc] ts)
  let ts ← take [.word "catchAccessed",.eq,.word "false",.semi,.word "try",.lc,
    .word "expObj",.semi,.rc,.word "catch",.lp,.word "e",.rp,.lc,.word "catchAccessed",.eq,
    .word "e",.word "instanceof",.word "ReferenceError"] ts
  let [] ← assertTrue "catchAccessed" (← take [.rc] (← finish ts)) | none
  pure (.scope x y)

def lexicalScript (ts : Tokens) : Option Program := do
  let (x,ts) ← literal (← take [.word "let",.word "x",.eq] ts)
  let ts ← take [.semi,.word "let",.word "ranCatch",.eq,.word "false",.semi,.word "try",.lc,
    .word "x",.eq] ts
  let (v,ts) ← literal ts
  let ts ← throwErrorValue "Error" (← take [.semi] ts)
  let (u,ts) ← literal (← take [.word "catch",.lc,.word "let",.word "x",.eq] ts)
  let ts ← take [.semi,.word "let",.word "y",.eq,.word "true",.semi,.word "ranCatch",.eq,
    .word "true",.semi,.rc] ts
  let ts ← assertSame (← assertTrue "ranCatch" ts)
  let (w,ts) ← literal (← take [.word "x",.comma] ts)
  let ts ← throws "ReferenceError" (← take [.rp,.semi] ts)
  let [] ← take [.word "y",.semi,.rc,.rp,.semi] ts | none
  pure (.lexical ⟨x,v,u,w⟩)

def replaceScript (ts : Tokens) : Option Program := do
  let ts ← raise false (← throws "Test262Error" ts)
  let ts ← throwErrorValue "Test262Error" (← take [.word "catch",.lc] ts)
  let [] ← take [.rc,.rp,.semi] ts | none
  pure .replace

def parse (ts : Tokens) : Option Program :=
  match ts with
  | ⟨.word "let",_⟩::_ => lexicalScript ts
  | ⟨.word "assert",_⟩::_ => replaceScript ts
  | _ => declaration ts <|> escape ts

end JsProof.Test262.TryCatch
