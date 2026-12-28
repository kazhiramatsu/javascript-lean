import Test262ForInEvalSearch
import Test262ForInGuardLex

/-!
Keep the two result variables distinct and preserve the order of
their checks. Distinguish bitwise & from && and consume the operand of
every indexOf call, including the required comparison with -1.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ForInEval
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take tight textToken)
open GeneratorMeta (ascii)
open ForInGuard (ne bitAnd testError)

def index (name : String) : List Lexeme := [.word name,.dot,.word "indexOf",.lp]

def comparisonTokens (name : String) (ts : Tokens) : Option (Values.Text × Tokens) := do
  let (needle,ts) ← textToken (← take (index name) ts)
  pure (needle,← take [.rp,ne,.minus,.number 1] ts)

def connective (mode : Join) :=
  match mode with
  | .short => Lexeme.both
  | .bitAnd => bitAnd

def checks (name : String) (mode : Join) :
    Nat → Tokens → Option (List Values.Text × Tokens)
  | 0,ts => some ([],ts)
  | n+1,ts => do
    let (q,ts) ← comparisonTokens name (← take [.lp] ts)
    let ts ← take [.rp] ts
    let ts ← if n = 0 then pure ts else take [connective mode] ts
    let (qs,ts) ← checks name mode n ts
    pure (q::qs,ts)

def allQueries (name : String) (mode : Join) (n : Nat) (braces : Bool)
    (ts : Tokens) : Option (List Values.Text × Tokens) := do
  let ts ← take [.word "if",.lp,.bang,.lp] ts
  let (qs,ts) ← checks name mode n ts
  let ts ← take [.rp,.rp] ts
  let ts ← if braces then take [.lc] ts else pure ts
  let ts ← testError [] ts
  let ts ← if braces then take [.rc] ts else pure ts
  pure (qs,ts)

def compareText (left right : String) (ts : Tokens) : Option Tokens := do
  let ts ← take [.word "if",.lp,.word left,ne,.word right,.rp,.lc] ts
  let ts ← testError [.plus,.word left] ts
  take [.rc] ts

def observations (array : Bool) (ts : Tokens) : Option (List Values.Text) := do
  if array then
    let ts ← compareText "__evaluated" "__str" ts
    let (qs,[]) ← allQueries "__str" .short 4 true ts | none
    pure qs
  else
    let (qs,ts) ← allQueries "__evaluated" .bitAnd 4 true ts
    let [] ← compareText "__str" "__evaluated" ts | none
    pure qs

end JsProof.Test262.ForInEval
