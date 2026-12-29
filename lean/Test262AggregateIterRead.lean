import Test262AggregateIterCases

/-!
Only a positive, array-sized termination bound reaches the counter checker. The actually expected values and counts are independent of the iterator. The ordered script requires the three distinct source locations and the helper check.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AggregateIter
open JsProof.Values JsProof.Objects
open GlobalVisibility (ascii varKey)
open ErrorRender (text)
open ErrorCause (hidden)
open Assignment.Closing (Hooks)
open Keyed.Constructor (Reason nextKey doneKey valueKey)
open JsProof.Test262.Runtime (Tokens Lexeme)
open GlobalVisibility (take)
open GlobalPrimitive (numberLit string message)

def same := [Lexeme.word "assert",.dot,.word "sameValue",.lp]
def callHead := [Lexeme.word "new",.word "AggregateError",.lp]
def nextHead := [Lexeme.word "next"] ++ methodHead

def expectedValues : Nat → Tokens → Option (List Nat × Tokens)
  | 0,_ => none
  | _+1,⟨.rb,_⟩::ts => some ([],ts)
  | n+1,ts => do
    let (x,more) ← numberLit ts
    match more with
    | ⟨.rb,_⟩::u => return ([x],u)
    | ⟨.comma,_⟩::u =>
      let (xs,v) ← expectedValues n u
      return (x::xs,v)
    | _ => none

def counterBody (ts : Tokens) : Option Program := do
  let a ← take ([.word "var",.word "count",.eq,.number 0,.semi,
    .word "var",.word "values",.eq,.lb,.rb,.semi,
    .word "var",.word "case1",.eq,.lc] ++ tagName ++ methodHead) ts
  let b ← take (nextHead ++ [.word "count",.addEq,.number 1,.semi]) (← returnsObject a)
  let (n+1,c) ← numberLit (← take [.word "done",.colon,.word "count",.same] (← returnsObject b)) | none
  guard (n ≤ Arrays.maxLength)
  let d ← take ([.comma,.word "get",.word "value"] ++ methodHead ++
    [.word "values",.dot,.word "push",.lp,.word "count",.rp,.rc,
      .rc,.semi,.rc,.rc,.semi,.rc,.rc,.semi] ++ callHead ++ [.word "case1",.rp,.semi] ++
      same ++ [.word "count",.comma]) c
  let (v,e) ← numberLit d
  let f ← take [.rp,.semi,.word "assert",.dot,.word "compareArray",.lp,.word "values",.comma,.lb] e
  let (xs,g) ← expectedValues (f.length+1) f
  let h ← arrow (← take ([.rp,.semi] ++ attempt ++ [.word "TypeError"]) g)
  let [] ← message (← take (callHead ++ [.rp,.semi,.rc]) h) | none
  return .array ⟨n,v,xs⟩

def logPush (ts : Tokens) : Option (Nat × Tokens) := do
  let (x,t) ← numberLit (← take [.word "sequence",.dot,.word "push",.lp] ts)
  return (x,← take [.rp,.semi] t)

def orderBody (ts : Tokens) : Option Program := do
  let (a,t) ← logPush (← take ([.word "let",.word "sequence",.eq,.lb,.rb,.semi,
    .word "const",.word "message",.eq,.lc,.word "toString"] ++ methodHead) ts)
  let ⟨.word "return",_⟩::⟨.str s,false⟩::u := t | none
  let (b,v) ← logPush (← take ([.semi,.rc,.rc,.semi,.word "const",.word "errors",.eq,.lc] ++
    tagName ++ methodHead) u)
  let (c,w) ← logPush (← take nextHead (← returnsObject v))
  let (n,x) ← numberLit (← take ([.word "done",.colon,.word "true",.rc,.semi,.rc,.rc,.semi,.rc,
      .rc,.semi] ++ callHead ++ [.word "errors",.comma,.word "message",.rp,.semi] ++ same ++
      [.word "sequence",.dot,.word "length",.comma]) (← returnsObject w))
  let [] ← take [.rp,.semi,.word "checkSequence",.lp,.word "sequence",.rp,.semi] x | none
  return .order ⟨a,b,c,s⟩ n

def parse (ts : Tokens) : Option Program := do
  match ts with
  | ⟨.word "let",_⟩::_ => orderBody ts
  | ⟨.word "var",_⟩::⟨.word "count",_⟩::_ => counterBody ts
  | [] => none
  | _ => return .failures (← casesRead (ts.length+1) ts)

end JsProof.Test262.AggregateIter
