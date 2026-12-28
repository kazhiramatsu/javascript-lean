import Test262WhileAbruptCheck
import Test262WhileGuardRead
import Test262ForOfSyntax

/-!
The strict and abstract inequality tokens are distinct. Catch bindings cannot shadow var slots. No ignored tail, trailing throw, dynamic message call or unvalidated label is admitted.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.WhileAbrupt
open JsProof.Test262.Runtime (Tokens Lexeme)
open JsProof.Test262.Runtime.Lex (Part)
open ForOf (Scalar smallNumber)
open ForInGuard (ne testError)
open AsyncFromSync (take tight)
open WhileGuard (readLoop)

def piece (line : Bool) : Char → List Char → Option (Part × List Char)
  | '!','='::'='::cs => some (.symbol ne,cs)
  | '!','='::cs => some (.symbol (.word "!="),cs)
  | c,cs => ForInGuard.piece line c cs

def scan : Nat → Bool → List Char → Option Tokens
  | 0,_,_ => none
  | _+1,_,[] => some []
  | n+1,line,c :: cs => do
    let (part,tail) ← piece line c cs
    let rest ← scan n part.after tail
    pure (part.emit line rest)

def lex (source : String) : JsProof.Result Tokens :=
  let cs := bytes source
  match scan (cs.length+1) false cs with
  | some ts => .ok ts
  | none => JsProof.reject "whileAbrupt" "unsupported operator in tested loop"

def write (name : String) (ts : Tokens) : Option (Scalar × Tokens) := do
  let (v,ts) ← Completions.literal (← take [.word name,.eq] ts)
  pure (v,← take [.semi] ts)

def compare (expr : List Lexeme) (ts : Tokens) : Option (Scalar × Tokens) := do
  let (v,ts) ← Completions.literal (← take ([.word "if",.lp] ++ expr ++ [ne]) ts)
  let ts ← take [.rp,.lc] ts
  let ts ← testError (.plus :: expr) ts <|> testError [] ts
  pure (v,← take [.rc] ts)

def catchStart (ts : Tokens) : Option Tokens := do
  let ts ← testError [] ts
  take [.rc,.word "catch",.lp,.word "e",.rp,.lc,.word "if",.lp,.word "e"] ts

def catchRef (name : String) (ts : Tokens) : Option Scalar := do
  let ts ← catchStart ts
  let ts ← take [.word "instanceof",.word "Test262Error",.rp,.word "throw"] ts
  let ts ← take [.word "e",.semi,.rc] (← tight ts)
  let (v,[]) ← compare [.word name] ts | none
  pure v

def absent (ts : Tokens) : Option Program := do
  let ts ← take [.word "var",.word "__in__do",.semi,.word "try",.lc,.word "do"] ts
  let (v,ts) ← write "__in__do" ts
  let ts ← take [.word "while",.lp,.word "abbracadabra",.rp,.semi] ts
  pure (.missingName v (← catchRef "__in__do" ts))

def thrown (ts : Tokens) : Option Program := do
  let ts ← take [.word "try",.lc,.word "while",.lp,.lp,.word "function",.lp,.rp,.lc,.word "throw"] ts
  let (n,ts) ← smallNumber (← tight ts)
  let ts := (take [.semi] ts).getD ts
  let ts ← take [.rc,.rp,.lp,.rp,.rp] ts
  let (v,ts) ← write "__in__while" ts
  let (caught,ts) ← Completions.literal (← take [ne] (← catchStart ts))
  let ts ← testError [.plus,.word "e"] (← take [.rp,.lc] ts)
  let (x,[]) ← compare [.word "typeof",.word "__in__while"] (← take [.rc,.rc] ts) | none
  pure (.iife n v caught x)

def throwingBody (ts : Tokens) : Option (Scalar × Tokens) := do
  let (v,ts) ← write "x" (← take [.lc,.word "var"] ts)
  pure (v,← take [.word "abaracadabara",.semi,.rc] ts)

def exception (ts : Tokens) : Option Program := do
  let ts ← take [.word "try",.lc] ts
  if let some ts := take [.word "do"] ts then
    let (v,ts) ← throwingBody ts
    let (g,ts) ← Completions.literal (← take [.word "while",.lp] ts)
    let x ← catchRef "x" (← take [.rp,.semi] ts)
    pure (.post g v x)
  else
    let (n,ts) ← smallNumber (← take [.word "while",.lp,.word "x",.word "!="] ts)
    let (v,ts) ← throwingBody (← take [.rp] ts)
    pure (.pre n v (← catchRef "x" ((take [.semi] ts).getD ts)))

def beforeName := "__in__do__before__break"
def afterName := "__in__do__after__break"

def jumpBody (ts : Tokens) : Option ((Scalar × Scalar) × Tokens) := do
  let (v,ts) ← write beforeName (← take [.lc] ts)
  let (w,ts) ← write afterName (← take [.word "break",.semi] ts)
  pure ((v,w),← take [.rc] ts)

def equality (ts : Tokens) : Option ((Scalar × Scalar) × Tokens) := do
  let (a,ts) ← Completions.literal ts
  let (b,ts) ← Completions.literal (← take [.same] ts)
  pure ((a,b),ts)

def jump (ts : Tokens) : Option Program := do
  let ts ← take [.word "var",.word beforeName,.comma,.word afterName,.semi] ts
  let (order,(a,b),(v,w),ts) ← readLoop equality jumpBody ts
  let (x,ts) ← compare [.word beforeName] ts
  let (y,[]) ← compare [.word "typeof",.word afterName] ts | none
  pure (.jump order a b v w x y)

def parse (ts : Tokens) := absent ts <|> thrown ts <|> exception ts <|> jump ts

end JsProof.Test262.WhileAbrupt
