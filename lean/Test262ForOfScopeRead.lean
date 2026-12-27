import Test262ForOfScopeObserve

/-!
Ordinary and noStrict readers are separate. Only the dedicated
sloppy eval reader accepts a direct call, with one exact decoded
string. It does not evaluate arbitrary dynamic source.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ForOf.Lexical
open JsProof.Test262.Runtime (Lexeme)
open AsyncFromSync (take)
open GeneratorMeta (ascii)

def declarations :=
  take [.word "var",.word "probeDecl",.comma,.word "probeExpr",.comma,.word "probeBody",.semi]

def sharedHead (ts : Tokens) :=
  take [.word "for",.lp,.word "let",.lb,.word "_"] ts

def sharedChecks (eval : Bool) (ts : Tokens) : Option (List Probe) := do
  let (a,ts) ← test .before (some "reference preceding statement") ts
  let (b,c,ts) ← if eval then do
    let (b,ts) ← test .decl (some "reference from ForDeclaration") ts
    let (c,ts) ← test .expr (some "reference from AssignmentExpression") ts
    pure (b,c,ts)
  else do
    let (b,ts) ← test .expr (some "reference from AssignmentExpression") ts
    -- The body-var Script spells this ForDelaration.
    let (c,ts) ← test .decl (some "reference from ForDelaration") ts
    pure (b,c,ts)
  let (d,ts) ← test .body (some "reference from statement body") ts
  let (e,[]) ← test .current (some "reference following statement") ts | none
  pure [a,b,c,d,e]

def bodyVar (ts : Tokens) : Option Program := do
  let ts ← take [.word "var",.word "probeExpr",.comma,.word "probeDecl",.comma,.word "probeBody",.semi] (← before ts)
  let (original,ts) ← assignAtom [.word "var",.word "x"] ts
  let ts ← defaultField (← take [.comma,.word "__",.eq] (← sharedHead ts))
  let ts ← capture "probeExpr" (← take [.lb,.lb] ts)
  let (v,ts) ← atom (← take [.rb,.rb,.rp,.word "var",.word "x",.eq] ts)
  let ts ← captureBody (← take [.comma,.word "___",.eq] ts)
  pure (.scope (shared original v false (← sharedChecks false ts)))

def evalText := ascii "var x = 2;"

def evalVar (ts : Tokens) : Option Program := do
  let (original,ts) ← assignAtom [.word "var",.word "x"] (← before ts)
  let ts ← sharedHead (← declarations ts)
  let ts ← defaultField (← take [.eq] ts)
  let ts ← take [.lb,.lb,.word "eval",.lp,.str evalText,.rp,.comma] ts
  let ts ← capture "probeExpr" ts
  let ts ← captureBody (← take [.rb,.rb,.rp] ts)
  pure (.scope (shared original (num 2) true (← sharedChecks true ts)))

def read (mode : Mode) (ts : Tokens) : Option Program :=
  match mode with
  | .both =>
    readTdz ts <|> readSum ts <|> readPattern ts <|> duplicate ts <|>
    simple false ts <|> readBoundary ts <|> emptyHead ts <|> bodyVar ts <|>
    iteration .absent ts <|> iteration .beforeArray ts <|> iteration .insideArray ts
  | .sloppy => simple true ts <|> asi ts
  | .eval => evalVar ts

theorem eval_only {ts p} (readable : read .eval ts = some p) : evalVar ts = some p :=
  readable

end JsProof.Test262.ForOf.Lexical
