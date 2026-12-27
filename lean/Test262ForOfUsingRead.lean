import Test262ForOfUsingProgram

/-!
The async head uses await using inside a synchronous for-of.
The reader requires the exact empty method, computed key, correct
callback form, unambiguous line joins and all checks. Initial item
references and expected object identities are decoded independently.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ForOf.Using
open JsProof.Test262.Runtime (Lexeme)
open AsyncFromSync (take tight)
open GeneratorMeta (ascii)

def asyncPrefix (kind : Hint) (ts : Tokens) : Option Tokens :=
  match kind with
  | .sync => some ts
  | .async => AsyncFromSync.start "async" ts

def resource (kind : Hint) (ts : Tokens) : Option Tokens := do
  let ts ← asyncPrefix kind (← take [.lc] ts)
  let methodName := match kind with
    | .sync => "dispose"
    | .async => "asyncDispose"
  take [.lb,.word "Symbol",.dot,.word methodName,.rb,.lp,.rp,.lc,.rc,.rc,.semi] ts

def beginLoop (kind : Hint) (ts : Tokens) : Option Tokens := do
  let ts ← take [.word "for",.lp] ts
  let ts ← match kind with
    | .sync => some ts
    | .async => AsyncFromSync.start "await" ts
  take [.word "x",.word "of",.lb] (← AsyncFromSync.start "using" ts)

def callbackBody (kind : Hint) (ts : Tokens) : Option Tokens := do
  let ts ← take [.word "function",.lp,.rp,.lc,.word "let",.word "x",.eq] ts
  let ts ← beginLoop kind (← resource kind ts)
  take [.word "x",.rb,.rp,.lc,.rc,.rc,.rp,.semi] ts

def shadow (g : Goal) (ts : Tokens) : Option Program := do
  match g with
  | .ordinary =>
    let ts ← take [.word "assert",.dot,.word "throws",.lp,.word "ReferenceError",.comma] ts
    let [] ← callbackBody .sync ts | none
    pure .tdz
  | .asyncScript =>
    let ts ← asyncPrefix .async (← take [.word "asyncTest",.lp] ts)
    let ts ← take [.word "function",.lp,.rp,.lc,.word "await",.word "assert",.dot,
      .word "throwsAsync",.lp,.word "ReferenceError",.comma] ts
    let ts ← callbackBody .async (← asyncPrefix .async ts)
    let [] ← take [.rc,.rp,.semi] ts | none
    pure .tdz
  | .asyncModule => none

def sourceItem : Reader Nat
  | ⟨.word "obj1",_⟩ :: ts => some (1,ts)
  | ⟨.word "obj2",_⟩ :: ts => some (2,ts)
  | ⟨.word "obj3",_⟩ :: ts => some (3,ts)
  | _ => none

def declaration (kind : Hint) (name : String) (ts : Tokens) : Option Tokens := do
  resource kind (← take [.word "const",.word name,.eq] ts)

def assertion (index : Nat) (message : String) (ts : Tokens) : Option (Nat × Tokens) := do
  let ts ← take [.word "assert",.dot,.word "sameValue",.lp,.word "f",
    .lb,.number index,.rb,.lp,.rp,.comma] ts
  let (want,ts) ← sourceItem ts
  let ts ← take [.comma,.str (ascii message),.rp,.semi] ts
  pure (want,ts)

def captures (g : Goal) (ts : Tokens) : Option Program := do
  guard (g ≠ .asyncScript)
  let ts ← take [.word "let",.word "f",.eq,.lb,.word "undefined",.comma,
    .word "undefined",.comma,.word "undefined",.rb,.semi] ts
  let ts ← declaration g.kind "obj1" ts
  let ts ← declaration g.kind "obj2" ts
  let ts ← declaration g.kind "obj3" ts
  let ts ← take [.word "let",.word "i",.eq,.number 0,.semi] ts
  let (a,ts) ← sourceItem (← beginLoop g.kind ts)
  let (b,ts) ← sourceItem (← take [.comma] ts)
  let (c,ts) ← sourceItem (← take [.comma] ts)
  let ts ← take [.rb,.rp,.lc,.word "f",.lb,.word "i"] ts
  let ts ← take [.increment,.rb,.eq,.word "function",.lp,.rp,.lc,.word "return"] (← tight ts)
  let ts ← take [.word "x",.semi,.rc,.semi,.rc] (← tight ts)
  let (x,ts) ← assertion 0 "`f[0]()` returns `obj1`" ts
  let (y,ts) ← assertion 1 "`f[1]()` returns `obj2`" ts
  let (z,[]) ← assertion 2 "`f[2]()` returns `obj3`" ts | none
  pure (.capture [a,b,c] [x,y,z])

def parse (g : Goal) (ts : Tokens) := shadow g ts <|> captures g ts

end JsProof.Test262.ForOf.Using
