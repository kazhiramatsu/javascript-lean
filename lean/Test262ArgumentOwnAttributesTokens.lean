import Test262ArgumentOwnAttributesLoop

/-! Index probes and own-descriptor reads only. Object references cannot be retained after the last query against the current snapshot. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ArgumentOwnAttributes
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)

open JsProof.Test262.Runtime (Tokens Lexeme)

def take : List Lexeme → Tokens → Option Tokens
  | [],ts => some ts
  | _,[] => none
  | k::ks,t::ts => if k = t.lexeme then take ks ts else none

def checkPrefix := [Lexeme.word "assert",.dot,.word "sameValue",.lp]
def closed := [Lexeme.rp,.semi]

def binding (seen : List String) (x : String) :=
  Realm.scriptIdentifier x && !["arguments","assert","undefined"].contains x && !seen.contains x

def probes (xs : String) : Nat → Tokens → Option (List Probe × Tokens)
  | n+1,⟨.word "assert",l⟩::ts => do
    let t ← take (checkPrefix ++ [.word xs,.dot,.word "indexOf",.lp]) (⟨.word "assert",l⟩::ts)
    let ⟨.str s,_⟩::t := t | none
    let ⟨.word b,_⟩::t ← take [.rp,.word ">=",.number 0,.comma] t | none
    guard (b == "true" || b == "false")
    let (ps,t) ← probes xs n (← take closed t)
    return (⟨s,b == "true"⟩::ps,t)
  | _,ts => some ([],ts)

def field (x : String) : Option Field :=
  match x with
  | "value" => some .value
  | "writable" => some .writable
  | "enumerable" => some .enumerable
  | "configurable" => some .configurable
  | "get" => some .getter
  | "set" => some .setter
  | _ => none

def reference (d : String) (ts : Tokens) : Option (Field × Tokens) := do
  let ⟨.word k,_⟩::ts ← take [.word d,.dot] ts | none
  return (← field k,ts)

def rhs (strict : Bool) (f d : String) (k : Field) : Tokens → Option (Query × Tokens)
  | ⟨.number n,_⟩::t => some (.literal k (num n),t)
  | ⟨.word "true",_⟩::t => some (.literal k (flag true),t)
  | ⟨.word "false",_⟩::t => some (.literal k (flag false),t)
  | ⟨.word x,l⟩::t => do
    if x == f then
      guard (!strict)
      return (.literal k (.object 2),t)
    let (right,t) ← reference d (⟨.word x,l⟩::t)
    return (.equal k right,t)
  | _ => none

def queryOne (strict : Bool) (f d : String) : Tokens → Option (Query × Tokens)
  | ⟨.word "typeof",_⟩::ts => do
    let (k,t) ← reference d ts
    return (.callable k,← take [.comma,.str (ascii "function")] t)
  | ⟨.word x,_⟩::⟨.comma,_⟩::⟨.word "undefined",_⟩::t => do
    guard (x == d)
    return (.missing,t)
  | ts => do
    let (k,t) ← reference d ts
    rhs strict f d k (← take [.comma] t)

def queries (strict : Bool) (f d : String) : Nat → Tokens → Option (List Query × Tokens)
  | n+1,⟨.word "assert",b⟩::ts => do
    let (q,t) ← queryOne strict f d (← take checkPrefix (⟨.word "assert",b⟩::ts))
    let (qs,t) ← queries strict f d n (← take closed t)
    return (q::qs,t)
  | _,t => some ([],t)

end JsProof.Test262.ArgumentOwnAttributes
