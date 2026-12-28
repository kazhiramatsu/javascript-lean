import Test262ForInScopeChecks

/-!
Lexical defaults run on a missing second character of "i", or a
missing first character of "". The direct eval profile accepts only the
single fixed declaration and only in the head expression.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ForInScope
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take)
open ForOf (semi)
open ForOf.Lexical (Probe Answer Place before test failed capture captureBody closure
  sameValue atom assignAtom declaration throws expression bindings lexicalChecks)
open GeneratorMeta (ascii)

def readLocal (whereCreated : Place) (ts : Tokens) : Option Program := do
  let ts ← if let .insideArray := whereCreated then before ts else some ts
  let (outside,ts) ← assignAtom [.word "let",.word "x"] ts
  let ts ← take ([.word "var"] ++ bindings whereCreated ++ [.semi,.word "for",.lp,
    .word "let",.lb,.word "x",.comma,.word "_",.eq]) ts
  let ts ← take [.rb,.word "in",.lc,.word "i",.colon] (← capture "probeDecl" ts)
  let ts ← if let .absent := whereCreated then take [.number 0] ts else expression ts
  let ts ← captureBody (← take [.rc,.rp] ts)
  let probes ← lexicalChecks whereCreated ts
  pure (.probe (.localX outside whereCreated) probes)

def bare (ts : Tokens) : Option Program := do
  let (outside,ts) ← assignAtom [.word "let",.word "x"] ts
  let ts ← take [.word "var",.word "probeExpr",.semi,.word "for",.lp,.word "let",
    .word "x",.word "in",.lc,.word "i",.colon] (← before ts)
  let ts ← take [.rc,.rp,.semi] (← expression ts)
  let (pre,ts) ← test .before none ts
  let (unbound,[]) ← failed ts | none
  pure (.probe (.bare outside) [pre,unbound])

def sharedChecks (direct : Bool) (ts : Tokens) : Option (List Probe) := do
  let (pre,ts) ← test .before (some "reference preceding statement") ts
  let step := test .decl (some "reference from ForDeclaration")
  let expr := test .expr (some "reference from AssignmentExpression")
  let (x,y,ts) ← if direct then do
      let (x,ts) ← step ts
      let (y,ts) ← expr ts
      pure (x,y,ts)
    else do
      let (x,ts) ← expr ts
      let (y,ts) ← step ts
      pure (x,y,ts)
  let (body,ts) ← test .body (some "reference from statement body") ts
  let (after,[]) ← test .current (some "reference following statement") ts | none
  pure [pre,x,y,body,after]

def head (ts : Tokens) : Option Tokens := do
  let ts ← take [.word "for",.lp,.word "let",.lb,.word "_",.eq] ts
  take [.rb,.word "in",.lc,.str [],.colon] (← capture "probeDecl" ts)

def variables (p : Place) := take ([.word "var"] ++ bindings p ++ [.semi])

def bodyVar (ts : Tokens) : Option Program := do
  let (a,ts) ← assignAtom [.word "var",.word "x"] (← variables .insideArray (← before ts))
  let ts ← capture "probeExpr" (← head ts)
  let (b,ts) ← atom (← take [.rc,.rp,.word "var",.word "x",.eq] ts)
  let ts ← captureBody (← take [.comma,.word "__",.eq] ts)
  pure (.probe (.sharedX a b false) (← sharedChecks false ts))

def evalVar (ts : Tokens) : Option Program := do
  let (a,ts) ← assignAtom [.word "var",.word "x"] (← before ts)
  let ts ← head (← variables .beforeArray ts)
  let ts ← take [.lp,.word "eval",.lp,.str (ascii "var x = 2;"),.rp,.comma] ts
  let ts ← captureBody (← take [.rp,.rc,.rp] (← capture "probeExpr" ts))
  pure (.probe (.sharedX a (ForOf.Lexical.num 2) true) (← sharedChecks true ts))

def read (mode : Mode) (ts : Tokens) : Option Program :=
  match mode with
  | .eval => evalVar ts
  | .both => readTdz ts <|> readDigits ts <|> readMembers ts <|> readBoundary ts <|>
      readLocal .absent ts <|> readLocal .beforeArray ts <|> readLocal .insideArray ts <|>
      bare ts <|> bodyVar ts

end JsProof.Test262.ForInScope
