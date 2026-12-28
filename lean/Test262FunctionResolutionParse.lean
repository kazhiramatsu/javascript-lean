import Test262FunctionResolutionBindings

/-!
Create ordinary function objects for dormant bodies. The syntax is checked even when no call occurs. A nested declaration is not installed in the Script scope.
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

def tag (x : String) :=
  rejectIf [.word "typeof",.word x,ne,.str (ascii "function")] [.plus,.word "typeof",.word x]

def dormantOne (x : String) (body : L) (ts : Tokens) : Option Tokens := do
  let ts ← take ([.word "function",.word x,.lp,.rp,.lc] ++ body) ts
  tag x (← take [.rc,.semi] (← finish ts))

def dormant : Reader Program := fun ts => do
  let (s,ts) ← textToken (← begin .declaration ts)
  let ts ← tag "__func" (← take [.rc,.semi] (← finish ts))
  let ts ← dormantOne "__func__2" [.word "b"] ts
  let ts ← dormantOne "__func__3" [.number 1] ts
  let ts ← dormantOne "__func__4" [.number 1,.plus,.word "c"] ts
  let ts ← dormantOne "__func__5" [.word "inc",.lp,.word "d",.rp] ts
  let ts ← dormantOne "__func__6" [.word "var",.word "B",.eq,.number 1] ts
  pure (.dormant s,ts)

def nested : Reader Program := fun ts => do
  let (a,ts) ← kind "__func" ts
  let (b,ts) ← kind "__gunc" ts
  let ts ← take [.word "function",.word "__gunc",.lp,.rp,.lc] (← begin .declaration ts)
  let ts ← take [.rc,.semi,.rc] (← returnTokens [.word "true"] ts)
  pure (.nested a b,ts)

end Read

abbrev lex := VariableGlobal.lex

def grammar (ts : Tokens) := Read.calls ts <|> Read.bindings ts <|> Read.dormant ts <|> Read.nested ts

end JsProof.Test262.FunctionResolution
