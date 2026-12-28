import Test262ForInGuardLex
import Test262ForInGuardProgram

/-!
Read every statement, comparison and branch of the three
guard forms. The expected key and counter values come from the
source. Arbitrary messages are accepted only as string literals.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ForInGuard
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take tight textToken)
open GeneratorMeta (ascii)
open ForOf (increment initializeVar smallNumber)

def queryFor (counter : String) (ts : Tokens) : Option (Values.Text × Tokens) := do
  let (v,ts) ← textToken (← take [.word "if",.lp,.word "p",.same] ts)
  let ts ← increment counter (← take [.rp,.lc] ts)
  pure (v,← take [.rc] ts)

def response (counter : String) (ts : Tokens) : Option (Nat × Tokens) := do
  let (n,ts) ← smallNumber (← take (Completions.same ++ [.word counter,.comma]) ts)
  pure (n,← take [.comma,.str (ascii counter),.rp,.semi] ts)

def readOwn (ts : Tokens) : Option Program := do
  let ts ← take [.word "var",.word "obj",.eq,.lc,.word "prop1",.colon] ts
  let (a,ts) ← Completions.literal ts
  let (b,ts) ← Completions.literal (← take [.comma,.word "prop2",.colon] ts)
  let (c,ts) ← Completions.literal (← take [.comma,.word "prop3",.colon] ts)
  let ts ← initializeVar "countProp1" (.number 0) (← take [.rc,.semi] ts)
  let ts ← initializeVar "countProp2" (.number 0) ts
  let ts ← initializeVar "countProp3" (.number 0) ts
  let ts ← take [.word "for",.lp,.word "var",.word "p",.word "in",.word "obj",.rp,.lc,
    .word "if",.lp,.word "obj",.dot,.word "hasOwnProperty",.lp,.word "p",.rp,.rp,.lc] ts
  let (x,ts) ← queryFor "countProp1" ts
  let (y,ts) ← queryFor "countProp2" ts
  let (z,ts) ← queryFor "countProp3" ts
  let (p,ts) ← response "countProp1" (← take [.rc,.rc] ts)
  let (q,ts) ← response "countProp2" ts
  let (r,[]) ← response "countProp3" ts | none
  pure (.count ⟨a,b,c⟩ ⟨x,y,z⟩ ⟨p,q,r⟩)

def readEmpty (ts : Tokens) : Option Program := do
  let ts ← take [.word "try",.lc,.word "for",.lp,.word "__key",.word "in"] ts
  let (what,ts) ← match ts with
    | ⟨.word "null",_⟩::tail => some (Nullish.null,tail)
    | ⟨.word "undefined",_⟩::tail => some (Nullish.undef,tail)
    | _ => none
  let ts ← take [.rp,.lc,.word "var",.word "key",.eq,.word "__key",.semi,.rc,.semi,.rc,
    .word "catch",.lp,.word "e",.rp,.lc] ts
  let ts ← take [.rc,.word "if",.lp,.word "key",ne,.word "undefined",.rp,.lc]
    (← testError [] ts)
  let [] ← take [.rc] (← testError [.plus,.word "key"] ts) | none
  pure (.empty what)

def readInvoke (ts : Tokens) : Option Program := do
  let ts ← take [.word "var",.word "x",.semi,.word "for",.lp,.word "x",.word "in",
    .word "function",.word "__func",.lp,.rp,.lc,.word "return"] ts
  let (v,ts) ← Completions.literal (← take [.lc,.word "a",.colon] (← tight ts))
  let ts ← take [.rc,.semi,.rc,.lp,.rp,.rp,.lc,.word "var",.word "__reached",.eq,.word "x",
    .semi,.rc,.semi,.word "if",.lp,.word "__reached",ne] ts
  let (expected,ts) ← textToken ts
  let [] ← take [.rc] (← testError [] (← take [.rp,.lc] ts)) | none
  pure (.invoke v expected)

def parse (ts : Tokens) := readOwn ts <|> readEmpty ts <|> readInvoke ts

end JsProof.Test262.ForInGuard
