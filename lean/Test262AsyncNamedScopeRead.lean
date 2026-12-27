import Test262AsyncNamedScopeCell

/-!
Read the surrounding Script and the direct eval payload separately. The three possible assignments all target the same bound identifier. The observer explicitly selects a value comparison, assert.throws, or a rejection caught in asyncTest.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncNamedScope
open JsProof.Test262.Runtime (Lexeme)
open AsyncFromSync (take tight)
abbrev Tokens := Runtime.Tokens
abbrev lexAll := AsyncFromSync.lexAll

def asynchronous : Tokens → Option (Bool × Tokens)
  | ⟨.word "async",_⟩ :: ts => do
    let ts ← tight ts
    pure (true,ts)
  | ts => some (false,ts)

def generator : Tokens → Bool × Tokens
  | ⟨.star,_⟩ :: ts => (true,ts)
  | ts => (false,ts)

def increment (name : String) (ts : Tokens) : Option Tokens := do
  let ts ← tight (← take [.word name] ts)
  take [.increment,.semi] ts

def assignment : List Lexeme :=
  [.word "BindingIdentifier",.eq,.number 1]

/-- The direct eval must decode to exactly one supported assignment.
No declaration, replacement eval or indirect reference is admitted. -/
def evalBody (source : Values.Text) : Bool :=
  let tokens := Runtime.Lex.scan false (source.length+1) false (source.map Char.ofNat)
  source.all (fun n => n < 128) &&
    match tokens with
    | some ts => decide (take assignment ts = some [])
    | none => false

def store (ts : Tokens) : Option (Site × Tokens) := do
  match ts with
  | ⟨.word "eval",_⟩ :: ⟨.lp,_⟩ :: ⟨.str s,_⟩ :: rest =>
    guard (evalBody s)
    let ts ← take [.rp,.semi] rest
    pure (.directEval,ts)
  | ⟨.lp,_⟩ :: ⟨.lp,_⟩ :: ⟨.rp,_⟩ :: ⟨.arrow,false⟩ :: more =>
    let ts ← take ([.lc] ++ assignment ++ [.semi,.rc,.rp,.lp,.rp,.semi]) more
    pure (.arrow,ts)
  | _ =>
    let ts ← take (assignment ++ [.semi]) ts
    pure (.direct,ts)

def definition (ts : Tokens) : Option (Bool × Bool × Site × Tokens) := do
  let ts ← take [.word "let",.word "callCount",.eq,.number 0,.semi,
    .word "let",.word "ref",.eq] ts
  let (asyn,ts) ← asynchronous ts
  let (gen,ts) := generator (← take [.word "function"] ts)
  let ts ← take [.word "BindingIdentifier",.lp,.rp,.lc] ts
  let (site,ts) ← store (← increment "callCount" ts)
  let ts ← tight (← take [.word "return"] ts)
  let ts ← take [.word "BindingIdentifier",.semi,.rc,.semi] ts
  return (asyn,gen,site,ts)

def asyncStart (ts : Tokens) : Option Tokens := do
  let ts ← tight (← take [.word "asyncTest",.lp,.word "async"] ts)
  let ts ← tight (← take [.lp,.rp] ts)
  take [.arrow,.lc] ts

def refCall : List Lexeme := [.word "ref",.lp,.rp]
def nextCall : List Lexeme := [.dot,.word "next",.lp,.rp]

def client (asyn gen failure : Bool) : List Lexeme :=
  match asyn,gen with
  | true,true =>
    [.lp,.word "await",.lp,.word "await"] ++ refCall ++ [.rp] ++ nextCall ++
      [.rp,.dot,.word "value"]
  | true,false => [.word "await"] ++ refCall
  | false,true => refCall ++ nextCall ++ (if failure then [] else [.dot,.word "value"])
  | false,false => refCall

def same : List Lexeme := [.word "assert",.dot,.word "sameValue",.lp]

def count (name : String) (ts : Tokens) : Option Tokens := do
  let ts ← take (same ++ [.word name,.comma,.number 1]) ts
  let ts := match ts with
    | ⟨.comma,_⟩ :: ⟨.str _,_⟩ :: more => more
    | _ => ts
  take [.rp,.semi] ts

def asyncError (gen : Bool) (ts : Tokens) : Option Tokens := do
  let ts ← take ([.word "let",.word "catchCount",.eq,.number 0,.semi,.word "try",.lc] ++
    client true gen true) ts
  let ts ← take [.rc,.word "catch",.lp,.word "error",.rp,.lc] ts
  let ts ← increment "catchCount" ts
  let ts ← take [.word "assert",.lp,.word "error",.word "instanceof",.word "TypeError",
    .rp,.semi,.rc] ts
  count "catchCount" ts

def syncError (gen : Bool) (ts : Tokens) : Option Tokens := do
  let ts ← tight (← take [.word "assert",.dot,.word "throws",.lp,.word "TypeError",
    .comma,.lp,.rp] ts)
  take ([.arrow,.lc] ++ client false gen true ++ [.semi,.rc,.rp,.semi]) ts

def observation (asyn gen : Bool) (ts : Tokens) : Option (Bool × Tokens) := do
  let ts ← if asyn then asyncStart ts else some ts
  match take (same ++ client asyn gen false ++ [.comma,.word "ref",.rp,.semi]) ts with
  | some tail => pure (false,tail)
  | none =>
    let ts ← if asyn then asyncError gen ts else syncError gen ts
    pure (true,ts)

def parse (ts : Tokens) : Option Program := do
  let (asyn,gen,site,ts) ← definition ts
  let (caught,ts) ← observation asyn gen ts
  let ts ← count "callCount" ts
  let [] ← take (if asyn then [.rc,.rp,.semi] else []) ts | none
  return ⟨asyn,gen,site,caught⟩

end JsProof.Test262.AsyncNamedScope
