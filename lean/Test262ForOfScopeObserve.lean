import Test262ForOfScopeVar

/-!
Read nested probes in the initializer, for-declaration default and
loop body. The injected expression can precede the array or be the
second element of the inner array, before initialization starts.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ForOf.Lexical
open JsProof.Test262.Runtime (Lexeme)
open AsyncFromSync (take)
open GeneratorMeta (ascii)

def named : Site → String
  | .before => "probeBefore"
  | .expr => "probeExpr"
  | .decl => "probeDecl"
  | .body => "probeBody"
  | .current => "x"

def subject : Site → List Lexeme
  | .current => [.word "x"]
  | site => [.word (named site),.lp,.rp]

def test (site : Site) (msg : Option String) (ts : Tokens) : Option (Probe × Tokens) := do
  let (x,ts) ← sameValue (subject site) msg ts
  pure (⟨site,x⟩,ts)

def failed (ts : Tokens) : Option (Probe × Tokens) := do
  let ts ← take (throws ++ [.word "probeExpr",.rp,.semi]) ts
  pure (⟨.expr,.referenceError⟩,ts)

def capture (name : String) (ts : Tokens) : Option Tokens := do
  closure (← take [.word name,.eq] ts)

def before (ts : Tokens) : Option Tokens := do
  semi (← capture "probeBefore" (← take [.word "var"] ts))

def expression (ts : Tokens) : Option Tokens := do
  typeofClosure (← take [.word "probeExpr",.eq] ts)

def defaultField (ts : Tokens) : Option Tokens := do
  let ts ← capture "probeDecl" ts
  take [.rb,.word "of"] ts

def captureBody (ts : Tokens) : Option Tokens := do
  semi (← capture "probeBody" ts)

def emptyHead (ts : Tokens) : Option Program := do
  let (outer,ts) ← assignAtom [.word "let",.word "x"] ts
  let ts ← take [.word "var",.word "probeExpr",.semi,.word "for",.lp,
    .word "let",.word "x",.word "of",.lp] (← before ts)
  let ts ← take [.comma,.lb,.rb,.rp,.rp,.semi] (← expression ts)
  let (x,ts) ← test .before none ts
  let (y,[]) ← failed ts | none
  pure (.scope (early outer [x,y]))

def bindings : Place → List Lexeme
  | .absent => [.word "probeDecl",.comma,.word "probeBody"]
  | .beforeArray => [.word "probeDecl",.comma,.word "probeExpr",.comma,.word "probeBody"]
  | .insideArray => [.word "probeExpr",.comma,.word "probeDecl",.comma,.word "probeBody"]

def input (place : Place) (ts : Tokens) : Option (Atom × Tokens) := do
  match place with
  | .absent =>
    let (v,ts) ← atom (← take [.lb,.lb] ts)
    pure (v,← take [.rb,.rb,.rp] ts)
  | .beforeArray =>
    let ts ← expression (← take [.lp] ts)
    let (v,ts) ← atom (← take [.comma,.lb,.lb] ts)
    pure (v,← take [.rb,.rb,.rp,.rp] ts)
  | .insideArray =>
    let (v,ts) ← atom (← take [.lb,.lb] ts)
    let ts ← expression (← take [.comma] ts)
    pure (v,← take [.rb,.rb,.rp] ts)

def lexicalChecks (place : Place) (ts : Tokens) : Option (List Probe) := do
  let (pre,ts) ← match place with
    | .absent => some ([],ts)
    | .beforeArray => do
      let (a,ts) ← failed ts
      pure ([a],ts)
    | .insideArray => do
      let (a,ts) ← test .before none ts
      let (b,ts) ← failed ts
      pure ([a,b],ts)
  let (decl,ts) ← test .decl (some "reference from ForDeclaration") ts
  let (body,ts) ← test .body (some "reference from statement body") ts
  if let .absent := place then
    let (x,[]) ← test .current none ts | none
    pure (pre ++ [decl,body,x])
  else
    guard ts.isEmpty
    pure (pre ++ [decl,body])

def iteration (place : Place) (ts : Tokens) : Option Program := do
  let ts ← if let .insideArray := place then before ts else some ts
  let (outside,ts) ← assignAtom [.word "let",.word "x"] ts
  let ts ← take ([.word "var"] ++ bindings place ++ [.semi,.word "for",.lp,.word "let",
    .lb,.word "x",.comma,.word "_"]) ts
  let ts ← if let .insideArray := place then take [.comma,.word "__"] ts else some ts
  let ts ← defaultField (← take [.eq] ts)
  let (inside,ts) ← input place ts
  let checks ← lexicalChecks place (← captureBody ts)
  pure (.scope (lexical outside inside place checks))

end JsProof.Test262.ForOf.Lexical
