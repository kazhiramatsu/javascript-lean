import Test262AsyncYieldIdentifierHeader

/-!
Complete client and observer syntax. The symbol test is a Boolean assertion. It precedes Object.keys in the synchronous scripts and follows it in the async scripts. No extra statements or trailing tokens are accepted.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncYieldIdentifier
open JsProof.Test262.Runtime (Lexeme)
open AsyncFromSync (take tight booleanToken)
open GeneratorMeta (ascii)

def test : List Lexeme := [.word "assert",.dot,.word "sameValue",.lp]

def numberTest (lhs : List Lexeme) (ts : Tokens) : Option (Nat × Tokens) := do
  let (n,ts) ← limit (← take (test ++ lhs ++ [.comma]) ts)
  return (n,← take [.rp,.semi] ts)

def enterCallback (ts : Tokens) : Option Tokens := do
  let ts ← take [.word "item",.dot,.word "then",.lp,.lp,.lc,.word "done",.comma,
    .word "value",.rc,.rp] ts
  take [.arrow,.lc] (← tight ts)

def leaveCallback (last : Bool) (ts : Tokens) : Option Tokens := do
  let ts ← take [.rc,.rp] ts
  if last then
    take [.dot,.word "then",.lp,.word "$DONE",.comma,.word "$DONE",.rp,.semi] ts
  else take [.semi] ts

def response (asyn : Bool) (ts : Tokens) : Option (Bool × Tokens) := do
  let lhs := if asyn then [.word "done"] else [.word "item",.dot,.word "done"]
  let (b,ts) ← booleanToken (← take (test ++ lhs ++ [.comma]) ts)
  return (b,← take [.rp,.semi] ts)

def count (ts : Tokens) : Option Nat := do
  let (n,[]) ← numberTest [.word "callCount"] ts | none
  return n

def simple (layout : Layout) (asyn : Bool) (ts : Tokens) : Option Program := do
  let ts ← take (beginItem ++ nextToken ++ endNext) ts
  let ts ← if asyn then enterCallback ts else pure ts
  let (b₁,ts) ← response asyn ts
  let lhs := if asyn then [.word "value"] else [.word "item",.dot,.word "value"]
  let ts ← take (test ++ lhs ++ [.comma,.word "undefined",.rp,.semi]) ts
  let ts ← if asyn then leaveCallback false ts else pure ts
  let (arg,ts) ← limit (← take ([.word "item",.eq] ++ nextToken) ts)
  let ts ← take endNext ts
  let ts ← if asyn then enterCallback ts else pure ts
  let (b₂,ts) ← response asyn ts
  let (v,ts) ← numberTest lhs ts
  let ts ← if asyn then leaveCallback true ts else pure ts
  return ⟨layout,asyn,.simple arg,some (.undefined b₁),.number b₂ v,← count ts⟩

def owns : List Lexeme :=
  [.word "assert",.lp,.word "Object",.dot,.word "prototype",.dot,.word "hasOwnProperty",
    .dot,.word "call",.lp,.word "value",.comma,.word "s",.rp,.comma,
    .str (ascii "s is an own property"),.rp,.semi]

def keys : List Lexeme :=
  [.word "Object",.dot,.word "keys",.lp,.word "value",.rp,.dot,.word "length"]

def fieldTest (name : String) := numberTest [.word "value",.dot,.word name]

def objects (layout : Layout) (asyn : Bool) (ts : Tokens) : Option Program := do
  let (p,ts) ← spreadArgs ts
  let ts ← if asyn then enterCallback ts else
    take [.word "var",.word "value",.eq,.word "item",.dot,.word "value",.semi] ts
  let (b,ts) ← response asyn ts
  let (x,ts) ← fieldTest "x" ts
  let (y,ts) ← fieldTest "y" ts
  let (z,ts) ← fieldTest "z" ts
  let (a,ts) ← fieldTest "a" ts
  let (bb,ts) ← fieldTest "b" ts
  let (s,ts) ← numberTest [.word "value",.lb,.word "s",.rb] ts
  let ts ← if asyn then pure ts else take owns ts
  let (len,ts) ← numberTest keys ts
  let ts ← if asyn then do leaveCallback true (← take owns ts) else pure ts
  return ⟨layout,asyn,.copies p,none,.object b ⟨x,y,z,a,bb,s,len⟩,← count ts⟩

def parseMode (strict : Bool) (ts : Tokens) : Option Program := do
  let prefixTokens : List Lexeme :=
    [.word "var",.word "s",.eq,.word "Symbol",.lp,.str (ascii "s"),.rp,.semi]
  let pref := take prefixTokens ts
  let (form,asyn,ts) ← header (pref.getD ts)
  let ts ← definition strict pref.isSome form ts
  let ts ← take iterator ts
  if pref.isSome then objects form asyn ts else simple form asyn ts

def parse := parseMode false

end JsProof.Test262.AsyncYieldIdentifier
