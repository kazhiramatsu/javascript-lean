import Test262FunctionResolutionRun
import Test262FunctionAliasParse
import Test262VariableGlobalLex

/-!
Complete source grammar for local, implicit, normal and abrupt initializer paths. ASI and the return and throw line restrictions are checked independently.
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

def named (s : String) := Lexeme.word s
def call (s : String) : L := [.word s,.lp,.rp]
def kind (name : String) := textCheck [.word "typeof",.word name]

def begin (form : Form) (ts : Tokens) :=
  match form with
  | .declaration => take [.word "function",.word "__func",.lp,.rp,.lc] ts
  | .expression => take [.word "var",.word "__func",.eq,.word "function",.lp,.rp,.lc] ts

def closing (form : Form) (ts : Tokens) : Option Tokens := do
  let ts ← take [.rc] ts
  if form = .expression then finish ts else pure ts

def returnTokens (result : L) (ts : Tokens) : Option Tokens := do
  let ts ← tight (← take [.word "return"] ts)
  finish (← take result ts)

def invoke (varName : String) (args : L) (ts : Tokens) : Option Tokens := do
  let ts ← take ([.word "try",.lc,.word "var",.word varName,.eq,.word "__func",.lp] ++ args ++ [.rp]) ts
  finish ts

def noFailure (x : String) (ts : Tokens) : Option Tokens := do
  noError [.plus,.word "e"] (← invoke x [] ts)

def localNull (form : Form) : Reader Program := fun ts => do
  let ts ← take [.word "var",.word "x",.eq,.word "null",.semi] (← begin form ts)
  let ts ← closing form (← returnTokens [.word "x"] ts)
  pure (.localNull form,← noFailure "x" ts)

def self (ts : Tokens) : Option Tokens := do
  expectedError (← take [.word "try",.lc,.word "x",.eq,.word "x",.semi] ts)

def scopedX (localX : Bool) : Reader Program := fun ts => do
  let ts ← begin .declaration ts
  let ts ← if localX then take [.word "var",.word "x",.eq,.word "true",.semi] ts
    else take [.word "x",.eq,.number 1,.semi] ts
  let ts ← closing .declaration (← returnTokens [.word "x"] ts)
  let ts ← noFailure "__x" (← self ts)
  if localX then
    let ts ← rejectIf [.bang,.lp,.word "__x",.rp] [.plus,.word "__x"] ts
    pure (.confined,← self ts)
  else
    let (a,ts) ← numberCheck [.word "__x"] ts
    let (b,ts) ← numberCheck [.word "x"] ts
    pure (.implicit a b,ts)

def abrupt (signal : Bool) : Reader Program := fun ts => do
  let ts ← if signal then take [.word "var",.word "CATCH_ME_IF_YOU_CAN",.eq,.word "true",.semi,
    .word "var",.word "__func",.eq,.word "function",.lp,.word "message",.rp,.lc] ts
    else begin .declaration ts
  let ts ← tight (← take [.word "var",.word "x",.eq,.number 1,.semi,.word "throw"] ts)
  let ts ← take [.lp] ts
  let (s,ts) ← if signal then do pure ([],← take [.word "message"] ts) else textToken ts
  let ts ← returnTokens [.word "x"] (← finish (← take [.rp] ts))
  let ts ← closing (if signal then .expression else .declaration) ts
  let ts ← invoke "x" (if signal then [.word "CATCH_ME_IF_YOU_CAN"] else []) ts
  let ts ← take [.rc,.word "catch",.lp,.word "e",.rp,.lc] (← failure [] ts)
  if signal then
    let ts ← rejectIf [.bang,.word "e"] [.plus,.word "e"] ts
    pure (.signal,← take [.rc] ts)
  else
    let (expected,ts) ← textCheck [.word "e"] ts
    pure (.throwText s expected,← take [.rc] ts)

def empty (form : Form) : Reader Program := fun ts => do
  let ts ← begin form (← take [.word "var",.word "x",.semi] ts)
  let ts ← take [.word "x",.eq] ts
  let (bare,ts) ← if let some ts := take [.number 1,.semi,.word "return",.semi] ts then
      pure (true,ts)
    else do pure (false,← take [.word "true",.semi] ts)
  let ts ← closing form ts
  let invoke := call "__func"
  let ts ← rejectIf (invoke ++ [ne,.word "undefined"]) (.plus :: invoke) ts
  let ts ← take [.semi] ts
  if bare then
    let (a,ts) ← numberCheck [.word "x"] ts
    pure (.bare form a,ts)
  else pure (.fallthrough form,← rejectIf [.bang,.word "x"] [.plus,.word "x"] ts)

def calls (ts : Tokens) :=
  localNull .declaration ts <|> localNull .expression ts <|> scopedX false ts <|> scopedX true ts <|>
  abrupt false ts <|> abrupt true ts <|> empty .declaration ts <|> empty .expression ts

end Read

end JsProof.Test262.FunctionResolution
