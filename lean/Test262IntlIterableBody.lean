import Test262IntlIterableSyntax

/-!
Read a self-iterable with a counter, an optional return hook, and
an optional exceptional branch. A complete iterator may omit the
semicolon after ++ only if the next if begins on a fresh line.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlIterable
open Values


open JsProof.Test262.Runtime (Lexeme)
open PromiseMethod (take)
namespace Read

def same : List Lexeme := [.word "assert",.dot,.word "sameValue",.lp]
def called : List Lexeme := [.word "this",.dot,.word "returnIsCalled"]

def returnMethod : Reader (Option Nat) := fun ts => do
  if let ⟨.str name,_⟩::t := ts then
    guard (name = [114,101,116,117,114,110])
    let t ← take ([.lp,.rp,.lc] ++ called ++ [.eq,.word "true",.semi] ++ same ++ access ++ [.comma]) t
    let (n,t) ← natural t
    return (some n,← take [.rp,.semi,.rc,.comma] t)
  return (none,ts)

def afterUpdate : Tokens → Option Tokens
  | ⟨.semi,_⟩::t => some t
  | t@(⟨.word "if",true⟩::_) => some t
  | _ => none

def series : Reader Body := fun ts => do
  let (check,t) ← returnMethod ts
  let t ← take [.word "count",.colon,.number 0,.comma] t
  let t ← if check.isSome then take [.word "returnIsCalled",.colon,.word "false",.comma] t else some t
  let ⟨.increment,false⟩::t ← take ([.word "next",.lp,.rp,.lc] ++ access) t | none
  let (test,t) ← trigger (← afterUpdate t)
  let (limit,t) ← natural (← take ([.word "if",.lp] ++ access ++ [.word "#lt"]) t)
  let t ← returns (← take [.rp,.lc] t)
  let t ← take ([.lc,.word "done",.colon,.word "false",.comma,.word "value",.colon,.word "String",.lp]
    ++ access ++ [.rp,.rc,.semi,.rc]) t
  let t ← take [.lc,.word "done",.colon,.word "true",.rc,.rc,.rc,.semi] (← returns t)
  return (.series ⟨check,test,limit⟩,t)

def body : Reader Body := fun ts => do
  let t ← take [.lc,.lb,.word "Symbol",.dot,.word "iterator",.rb,.lp,.rp,.lc] ts
  if let some t := raises t then return (.acquireFailure,← take [.semi,.rc,.rc,.semi] t)
  series (← take [.word "this",.semi,.rc,.comma] (← returns t))

def declared : Body → Bool
  | .acquireFailure => true
  | .series info =>
    match info.trigger with
    | some (_,.throwNext) | some (_,.throwValue) => true
    | _ => false

def hasReturn : Body → Bool
  | .series info => info.closeAt.isSome
  | _ => false

end Read
end JsProof.Test262.IntlIterable
