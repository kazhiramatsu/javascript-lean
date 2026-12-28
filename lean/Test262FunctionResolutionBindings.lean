import Test262FunctionResolutionCalls

/-!
Two explicit assignments allocate two functions. Duplicate declarations instantiate only the last function and do not repeat side effects when reached. IdentifierName decoding is delegated to VariableGlobal.lex.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.FunctionResolution
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken numberToken)
open FunctionNew.Read (Reader L dot guardEnd rejectIf failure)
open FunctionReturn.Read (noError expectedError)
open FunctionAlias.Read (textCheck numberCheck)
open FunctionNew (Form)
open GeneratorMeta (ascii unpack)
open ForInGuard (ne)

namespace Read

def privateExpr : Reader Program := fun ts => do
  let ts ← take [.word "var",.word "__func",.eq,.word "function",.word "__exp__func",.lp,.rp,
    .lc,.word "return"] ts
  let (n,ts) ← numberToken (← tight ts)
  let ts ← take [.rc,.semi] (← finish ts)
  let (a,ts) ← kind "__func" ts
  let (b,ts) ← kind "__exp__func" ts
  pure (.privateExpr n a b,ts)

def textBody (ts : Tokens) : Option (Values.Text × Tokens) := do
  let ts ← take [.lp,.rp,.lc,.word "return"] ts
  let (v,ts) ← textToken (← tight ts)
  pure (v,← take [.rc] (← finish ts))

def method : Reader Program := fun ts => do
  let (s,ts) ← textBody (← take [.word "function",.word "__ziggy__func"] ts)
  let ts ← take [.word "var",.word "__music_box",.eq,.lc,.rc,.semi,
    .word "__music_box",.dot,.word "ziggy",.eq,.word "__ziggy__func",.semi] ts
  let field := dot "__music_box" "ziggy"
  let (a,ts) ← textCheck (.word "typeof" :: field) ts
  let (b,ts) ← textCheck (field ++ [.lp,.rp]) ts
  pure (.method s a b,ts)

def deletion (inside : Bool) : Reader Program := fun ts => do
  let (s,ts) ← textToken (← take [.word "ALIVE",.eq] ts)
  let ts ← finish ts
  let ts ← if inside then take [.word "function",.word "__cont",.lp,.rp,.lc] ts else pure ts
  let ts ← begin .declaration ts
  let ts ← take [.rc,.semi] (← returnTokens [.word "ALIVE"] ts)
  let ts ← rejectIf [.word "delete",.word "__func"] [] ts
  let c := call "__func"
  let ts ← rejectIf (c ++ [ne,.word "ALIVE"]) (.plus :: c) ts
  let ts ← if inside then take [.rc,.semi,.word "__cont",.lp,.rp,.semi] ts else pure ts
  pure (.deletion inside s,ts)

def initialized (first named : Bool) : Reader (Values.Text × Values.Text) := fun ts => do
  let ts ← if first then take [.word "var"] ts else pure ts
  let ts ← take [.word "__func",.eq,.word "function"] ts
  let ts ← if named then take [.word "__func"] ts else pure ts
  let (s,ts) ← textBody ts
  let ts ← take [.semi,.word "var",.word "__result",.eq,.word "__func",.lp,.rp,.semi] ts
  let (expected,ts) ← textCheck [.word "__result"] ts
  pure ((s,expected),ts)

def expressions (named : Bool) : Reader Program := fun ts => do
  let ts ← invoke "__result" [] ts
  let ts ← take [.rc,.word "catch",.lp,.word "e",.rp,.lc] (← failure [] ts)
  let ts ← rejectIf [.lp,.word "e",.word "instanceof",.word "TypeError",.rp,ne,.word "true"]
    [.plus,.lp,.word "e",.rp] ts
  let ((s,a),ts) ← initialized true named (← take [.rc] ts)
  let ((t,b),ts) ← initialized false named ts
  pure (.expressions named s t a b,ts)

def overwrite (inside : Bool) : Reader Program := fun ts => do
  let ts ← if inside then take [.lp,.word "function",.lp,.rp,.lc] ts else pure ts
  let (tag,ts) ← kind "__decl" ts
  let (n,ts) ← numberToken (← take [.word "var",.word "__decl",.eq] ts)
  let (expected,ts) ← numberCheck [.word "__decl"] (← take [.semi] ts)
  let ts ← take [.word "function",.word "__decl",.lp,.rp,.lc] ts
  let ts ← take [.rc] (← returnTokens [.number 1] ts)
  let ts ← if inside then take [.rc,.rp,.lp,.rp,.semi] ts else pure ts
  pure (.overwrite inside n tag expected,ts)

def duplicate : Reader Program := fun ts => do
  let ts ← begin .declaration ts
  let (n,ts) ← numberToken (← tight (← take [.word "return"] ts))
  let ts ← take [.rc,.semi,.word "var",.word "__store__func",.eq,.word "__func",.semi,
    .word "var",.word "__1",.eq,.word "__func",.lp,.rp,.semi] (← finish ts)
  let (s,ts) ← textBody (← take [.word "function",.word "__func"] ts)
  let ts ← take [.semi,.word "var",.word "__A",.eq,.word "__func",.lp,.rp,.semi] ts
  let ts ← rejectIf [.word "__store__func",ne,.word "__func"] [.plus,.word "__store__func"] ts
  pure (.duplicate n s,← rejectIf [.word "__1",ne,.word "__A"] [.plus,.word "__1"] ts)

def declaration : Reader Values.Text := fun ts => do
  let (s,ts) ← textBody (← take [.word "function",.word "__func"] ts)
  pure (s,← take [.semi] ts)

def last : Reader Program := fun ts => do
  let ts ← noError [] (← invoke "__result" [] ts)
  let (a,ts) ← textCheck [.word "__result"] ts
  let (x,ts) ← declaration ts
  let ts ← take [.word "__result",.eq,.word "__func",.lp,.rp,.semi] ts
  let (b,ts) ← textCheck [.word "__result"] ts
  let (y,ts) ← declaration ts
  pure (.last x y a b,ts)

def escaped : Reader Program := fun ts => do
  let (s,ts) ← textCheck (call "__func") ts
  let (a,ts) ← declaration ts
  let (b,ts) ← declaration ts
  if let some (c,ts) := declaration ts then pure (.escaped [a,b] c s,ts)
  else pure (.escaped [a] b s,ts)

def bindings (ts : Tokens) :=
  privateExpr ts <|> method ts <|> deletion false ts <|> deletion true ts <|>
  expressions false ts <|> expressions true ts <|> overwrite false ts <|> overwrite true ts <|>
  duplicate ts <|> last ts <|> escaped ts

end Read

end JsProof.Test262.FunctionResolution
