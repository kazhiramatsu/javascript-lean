import Test262ShadowRouteCounter
import Test262ShadowEffectsRead

/-!
Read every inner string, including code sent through the nested evaluator.
The grammar separates the global count and myValue projections.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ShadowRoute
open JsProof.Values
open GlobalVisibility (ascii)
open ShadowCall (Realm World Val Fn End Completion Call Executor Stable Extends
  transfer Transferred invoke Applies invoke_iff)
open JsProof.Test262.Runtime (Tokens Lexeme Token)
open GlobalVisibility (take)
open GlobalPrimitive (string boolean numberLit message)
open ShadowEval (decode quoted literal)
open ShadowWrap (zeroArrow)
open ShadowCall (sameHead expected)
open ShadowEffects (lineArrow)

abbrev lex := ShadowEval.lex

def global (s : String) : List Lexeme := [.word "globalThis",.dot,.word s]
def create (n : String) : List Lexeme :=
  [.word "const",.word n,.eq,.word "new",.word "ShadowRealm",.lp,.rp,.semi]

def myValue (ts : Tokens) : Option Request := do
  let t ← take (global "myValue") ts
  if t.isEmpty then return .read
  let (s,t) ← string (← take [.eq] t)
  guard (t.isEmpty || (take [.semi] t).any List.isEmpty)
  return .write (.text s)

def numeric (ts : Tokens) : Option Request := do
  if let some [] := take (global "count") ts then return .read
  if let some [] := take (global "wrapped") ts then return .load
  let count := global "count" ++ [.eq,.number 0,.semi]
  if let some t := take count ts then
    let [] ← take (global "count" ++ [.addEq,.number 1,.semi]) (← zeroArrow t) | none
    return .create .bump
  let t ← take (global "wrapped" ++ [.eq,.word "undefined",.semi] ++ count ++
    [.lp,.word "fn",.rp]) ts
  let [] ← take (global "wrapped" ++ [.eq,.word "fn",.semi]) (← lineArrow t) | none
  return .create .store

def interpret (counter : Bool) (s : Text) : Option Request := do
  let ts ← decode s
  if counter then numeric ts else myValue ts

def linkScript (s : Text) : Option Unit := do
  let t ← take (create "realm2" ++ [.lp,.word "str",.rp]) (← decode s)
  let [] ← take [.word "realm2",.dot,.word "evaluate",.lp,.word "str",.rp,.semi]
    (← lineArrow t) | none

def headAt (second nested : Bool) : List Lexeme :=
  if second && nested then [.word "realm2Evaluate",.lp]
  else [.word (if second then "realm2" else "realm1"),.dot,.word "evaluate",.lp]

def quoteAt (second nested : Bool) (ts : Tokens) : Option (Text × Tokens) := do
  let (s,t) ← quoted (← take (headAt second nested) ts)
  return (s,← take [.rp] t)

def action (second nested : Bool) (ts : Tokens) : Option (Text × Tokens) := do
  let (s,t) ← quoteAt second nested ts
  return (s,← take [.semi] t)

def bridgeSetup (ts : Tokens) : Option Tokens := do
  let (s,t) ← action false false (← take [.word "const",.word "realm2Evaluate",.eq] ts)
  linkScript s
  return t

def assertionEnd (ts : Tokens) : Option Tokens := do
  if let some t := take [.rp,.semi] ts then return t
  let (_,t) ← quoted (← take [.comma] ts)
  take [.rp,.semi] t

def snapshot (second nested : Bool) (ts : Tokens) : Option (Text × Datum × Tokens) := do
  let (s,t) ← quoteAt second nested (← take sameHead ts)
  let (d,t) ← literal (← take [.comma] t)
  return (s,d,← assertionEnd t)

def firstView (counter : Bool) (ts : Tokens) : Option (Datum × Tokens) := do
  let (s,d,t) ← snapshot false false ts
  let .read ← interpret counter s | none
  return (d,t)

def ne (a b : String) (ts : Tokens) : Option Tokens := do
  assertionEnd (← take [.word "assert",.dot,.word "notSameValue",.lp,
    .word a,.comma,.word b] ts)

end JsProof.Test262.ShadowRoute
