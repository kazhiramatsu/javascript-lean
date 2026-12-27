import Test262AsyncConstructRead
import Test262AsyncConstructCounter

/-!
Only an empty anonymous async generator expression can be evaluated
in a fresh realm. The optional discarded zero is part of the expression
grammar. The generated body's code is read independently.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncConstruct.Foreign
open JsProof.Test262.Runtime (Lexeme)
open AsyncFromSync (take numberToken textToken assertionEnd same finish)

def realm (name : String) (ts : Tokens) : Option Tokens := do
  finish (← take [.word "var",.word name,.eq,.word "$262",.dot,.word "createRealm",.lp,.rp,
    .dot,.word "global"] ts)

def evalLiteral (name : String) (zero : Bool) (ts : Tokens) : Option Tokens := do
  let (source,ts) ← textToken (← take [.word name,.dot,.word "eval",.lp] ts)
  let code ← take (if zero then [.lp,.number 0,.comma] else [.lp]) (← tokenize source)
  let [] ← take [.rc,.rp] (← literalHead code) | none
  take [.rp] ts

def ctorBinding (name ctor : String) (ts : Tokens) : Option Tokens := do
  let ts ← take [.word "var",.word ctor,.eq] ts
  finish (← take [.dot,.word "constructor"] (← evalLiteral name false ts))

def getProtoHead : List Lexeme := [.word "Object",.dot,.word "getPrototypeOf",.lp]

def targetBinding (realm : String) (ts : Tokens) : Option Tokens := do
  finish (← take [.word "var",.word "newTarget",.eq,.word "new",.word realm,.dot,
    .word "Function",.lp,.rp] ts)

def beginConstruct (name : String) : List Lexeme :=
  [.word "fn",.eq,.word "Reflect",.dot,.word "construct",.lp,.word name,.comma,.lb]

def closeConstruct (ts : Tokens) : Option Tokens := do
  finish (← take [.rb,.comma,.word "newTarget",.rp] ts)

def observedBase (name : String) (ts : Tokens) : Option Tokens := do
  assertionEnd [] (← take (same ++ getProtoHead ++ [.word "fn",.rp,.comma,.word name,.dot,
    .word "prototype"]) ts)

def setPrototype : List Lexeme := [.word "newTarget",.dot,.word "prototype",.eq]

def replacement : Tokens → Option (Sample × Tokens)
  | ⟨.word "true",_⟩::ts => some (.scalar (.flag true),ts)
  | ⟨.word "false",_⟩::ts => some (.scalar (.flag false),ts)
  | ⟨.word "null",_⟩::ts => some (.scalar .null,ts)
  | ⟨.word "undefined",_⟩::ts => some (.scalar .undef,ts)
  | ⟨.number n,_⟩::ts => some (.scalar (.number (.ofNat n)),ts)
  | ⟨.str s,_⟩::ts => some (.scalar (.text s),ts)
  | ⟨.word "Symbol",_⟩::ts => do pure (.symbol,← take [.lp,.rp] ts)
  | _ => none

def trials : Nat → Tokens → Option (List Sample)
  | _,[] => some []
  | 0,_ => none
  | n+1,ts => do
    let (v,ts) ← replacement (← take setPrototype ts)
    let ts ← closeConstruct (← take (beginConstruct "AsyncGeneratorFunction") (← finish ts))
    let ts ← observedBase "OtherAsyncGeneratorFunction" ts
    pure (v::(← trials n ts))

def repeated (ts : Tokens) : Option Script := do
  let ts ← realm "other" (← declaration ts)
  let ts ← take ([.word "var",.word "OtherAsyncGeneratorFunction",.eq] ++ getProtoHead) ts
  let ts ← finish (← take [.rp,.dot,.word "constructor"] (← evalLiteral "other" true ts))
  let ts ← finish (← take [.word "var",.word "fn"] (← targetBinding "other" ts))
  let tests ← trials 12 ts
  guard (!tests.isEmpty)
  pure (.loop tests)

def effect (ts : Tokens) : Option Script := do
  let ts ← realm "realmA" ts
  let calls := [Lexeme.word "realmA",.dot,.word "calls"]
  let ts ← finish (← take (calls ++ [.eq,.number 0]) ts)
  let ts ← ctorBinding "realmA" "aAsyncGeneratorFunction" ts
  let ts ← take ([.word "var",.word "aAsyncGeneratorPrototype",.eq] ++ getProtoHead) ts
  let ts ← finish (← take [.dot,.word "prototype",.rp] (← evalLiteral "realmA" false ts))
  let ts ← ctorBinding "realmB" "bAsyncGeneratorFunction" (← realm "realmB" ts)
  let ts ← finish (← take (setPrototype ++ [.word "null"]) (← targetBinding "realmB" ts))
  let (body,ts) ← textToken (← take (.word "var" :: beginConstruct "aAsyncGeneratorFunction") ts)
  let ts ← observedBase "bAsyncGeneratorFunction" (← closeConstruct ts)
  let ts ← assertionEnd [] (← take (same ++ getProtoHead ++ [.word "fn",.dot,.word "prototype",
    .rp,.comma,.word "aAsyncGeneratorPrototype"]) ts)
  let ts ← finish (← take [.word "var",.word "gen",.eq,.word "fn",.lp,.rp] ts)
  let ts ← assertionEnd [] (← take [.word "assert",.lp,.word "gen",.word "instanceof",
    .word "realmA",.dot,.word "Object"] ts)
  let ts ← finish (← take [.word "gen",.dot,.word "next",.lp,.rp] ts)
  let (n,ts) ← numberToken (← take (same ++ calls ++ [.comma]) ts)
  let [] ← assertionEnd [] ts | none
  pure (.effect body n)

def parseSource (ts : Tokens) : Option Script := repeated ts <|> effect ts

end JsProof.Test262.AsyncConstruct.Foreign
