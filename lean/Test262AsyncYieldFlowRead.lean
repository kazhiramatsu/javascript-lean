import Test262AsyncYieldFlowClients

/-!
Respect YieldExpression's restricted line break before an operand or a star. A line break after the star is permitted. A line break before the standalone number inserts a semicolon after yield. Only the empty async delegate is supported.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncYieldFlow
open JsProof.Test262.Runtime (Lexeme)
open AsyncFromSync (take tight)

def generatorStart (ts : Tokens) : Option Tokens := do
  let ts ← tight (← take [.word "async"] ts)
  take [.word "function",.star,.lp,.rp,.lc] ts

def assigned (name : String) (ts : Tokens) : Option Tokens := do
  generatorStart (← take [.word "var",.word name,.eq] ts)

def inlineStart (ts : Tokens) : Option Tokens := do
  let ts ← generatorStart (← take [.word "var",.word "iter",.eq,.lp] ts)
  tight (← take [.word "yield"] ts)

def inlineEnd : List Lexeme := [.semi,.rc,.rp,.lp,.rp,.semi]

def awaitValue (input : Tokens) : Option Program := do
  let ts ← take [.word "await"] (← inlineStart input)
  match ts with
  | ⟨.word "new",_⟩ :: rest =>
    let ts ← take [.word "Promise",.lp,.word "function",.lp,.word "resolve",.rp,
      .lc,.word "resolve",.lp] rest
    let (v,ts) ← datum ts
    let ts ← take ([.rp,.semi,.rc,.rp] ++ inlineEnd) ts
    readClients (.awaiting .promise v) 2 ts
  | _ =>
    let (v,ts) ← datum ts
    readClients (.awaiting .literal v) 2 (← take inlineEnd ts)

def thenable (ts : Tokens) : Option Program := do
  let ts ← take [.word "var",.word "thenable",.eq,.lc,.word "then",.colon,
    .word "function",.lp,.word "resolve"] ts
  let (reject,ts) := match ts with
    | ⟨.comma,_⟩ :: ⟨.word "reject",_⟩ :: rest => (true,rest)
    | _ => (false,ts)
  let ts ← take [.rp,.lc,.word "resolve",.lp] ts
  match ts with
  | ⟨.word name,_⟩ :: rest =>
    let resolver ← match name with
      | "resolve" => some Resolver.resolve
      | "reject" => if reject then some Resolver.reject else none
      | _ => none
    let ts ← take [.rp,.semi,.rc,.comma,.rc,.semi] rest
    let ts ← take [.word "thenable",.semi,.rc,.lp,.rp,.rp,.semi] (← inlineStart ts)
    callback resolver ts
  | _ =>
    let (v,ts) ← datum ts
    let ts ← take [.rp,.semi,.rc,.rc,.semi] ts
    let ts ← take ([.word "await",.word "thenable"] ++ inlineEnd) (← inlineStart ts)
    readClients (.awaiting .thenable v) 2 ts

def iterator (name fn : String) : List Lexeme :=
  [.word "var",.word name,.eq,.word fn,.lp,.rp,.semi]

def generatorEnd : List Lexeme := [.semi,.rc,.semi]

def nested (ts : Tokens) : Option Program := do
  let ts ← take [.word "yield"] (← assigned "g" ts)
  match ts with
  | ⟨.word "yield",false⟩ :: tail =>
    let (v,ts) ← datum (← tight tail)
    let ts ← take (generatorEnd ++ iterator "iter" "g") ts
    readClients (.nested v) 3 ts
  | ⟨.number n,true⟩ :: rest =>
    let ts ← take (generatorEnd ++ iterator "iter" "g") rest
    readClients (.line n) 2 ts
  | _ => none

def pair (input : Tokens) : Option Program := do
  let ts ← take ([.word "yield"] ++ generatorEnd) (← assigned "g1" input)
  let ts ← tight (← take [.word "yield"] (← assigned "g2" ts))
  let (v,ts) ← datum ts
  let ts ← take (generatorEnd ++ iterator "iter1" "g1") ts
  let (left,ts) ← responses "iter1" false 2 ts
  let (right,[]) ← responses "iter2" true 2 (← take (iterator "iter2" "g2") ts) | none
  return ⟨.pair v,left ++ right⟩

def delegate (ts : Tokens) : Option Program := do
  let ts ← take [.rc,.semi,.lp] (← assigned "g" ts)
  let ts ← take [.word "yield"] (← generatorStart ts)
  let ts ← take [.star,.word "g",.lp,.rp,.semi,.rc,.rp,.lp,.rp] (← tight ts)
  let (c,[]) ← response [] true ts | none
  return ⟨.delegate,[c]⟩

def parse (ts : Tokens) : Option Program :=
  match ts with
  | ⟨.word "var",_⟩ :: ⟨.word "g",_⟩ :: _ => nested ts <|> delegate ts
  | ⟨.word "var",_⟩ :: ⟨.word "g1",_⟩ :: _ => pair ts
  | ⟨.word "var",_⟩ :: ⟨.word "thenable",_⟩ :: _ => thenable ts
  | _ => awaitValue ts

end JsProof.Test262.AsyncYieldFlow
