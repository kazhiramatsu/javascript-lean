import Test262AsyncYieldFlowSyntax

/-!
Read every inspection, including the success and failure callback positions. Early next requests use then(undefined,$DONE). Exactly the last one uses then($DONE,$DONE).
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncYieldFlow
open Values (Datum)
open JsProof.Test262.Runtime (Lexeme)
open AsyncFromSync (take tight)

abbrev Tokens := Runtime.Tokens
abbrev lexAll := AsyncFromSync.lexAll

def datum : Tokens → Option (Datum × Tokens)
  | ⟨.word "undefined",_⟩ :: ts => some (.undef,ts)
  | ⟨.str s,_⟩ :: ts => some (.text s,ts)
  | ⟨.number n,_⟩ :: ts => if n ≤ 1000 then some (.number (.ofNat n),ts) else none
  | _ => none

def bit : Tokens → Option (Bool × Tokens)
  | ⟨.word "true",_⟩ :: ts => some (true,ts)
  | ⟨.word "false",_⟩ :: ts => some (false,ts)
  | _ => none

def same (object field : String) : List Lexeme :=
  [.word "assert",.dot,.word "sameValue",.lp,.word object,.dot,.word field,.comma]

def message : Tokens → Option Tokens
  | ⟨.comma,_⟩ :: ⟨.str _,_⟩ :: ⟨.rp,_⟩ :: ⟨.semi,_⟩ :: ts => some ts
  | ⟨.rp,_⟩ :: ⟨.semi,_⟩ :: ts => some ts
  | _ => none

def calls (receiver : List Lexeme) : List Lexeme :=
  receiver ++ [.dot,.word "next",.lp,.rp,.dot,.word "then",.lp,.word "function",.lp,
    .word "result",.rp,.lc]

def tail : List Lexeme :=
  [.rc,.rp,.dot,.word "then",.lp]

def finish (last : Bool) (ts : Tokens) : Option Tokens :=
  take (tail ++ [.word (if last then "$DONE" else "undefined"),.comma,.word "$DONE",.rp,.semi]) ts

def response (receiver : List Lexeme) (last : Bool) (ts : Tokens) : Option (Client × Tokens) := do
  let (v,ts) ← datum (← take (calls receiver ++ same "result" "value") ts)
  let (d,ts) ← bit (← take (same "result" "done") (← message ts))
  let ts ← finish last (← message ts)
  return (⟨.value v d,last⟩,ts)

def responses (name : String) (final : Bool) :
    Nat → Tokens → Option (List Client × Tokens)
  | 0, ts => some ([],ts)
  | n+1, ts => do
    let (c,ts) ← response [.word name] (n == 0 && final) ts
    let (cs,ts) ← responses name final n ts
    return (c :: cs,ts)

def readClients (body : Body) (count : Nat) (ts : Tokens) : Option Program := do
  let (cs,[]) ← responses "iter" true count ts | none
  return ⟨body,cs⟩

def resolverName : Resolver → String
  | .resolve => "resolve"
  | .reject => "reject"

def callback (r : Resolver) (ts : Tokens) : Option Program := do
  let x := resolverName r
  let ts ← take (calls [.word "iter"] ++ [.word "var",.word x,.eq,.word "result",.dot,.word "value",
    .semi,.word "assert",.lp,.bang,.word "isConstructor",.lp,.word x,.rp,.rp,.semi]) ts
  let ⟨.number length,_⟩ :: ts ← take (same x "length") ts | none
  guard (length ≤ 1000)
  let ⟨.str name,_⟩ :: ts ← take (same x "name") (← message ts) | none
  let [] ← finish true (← message ts) | none
  return ⟨.expose r,[⟨.function length name,true⟩]⟩

end JsProof.Test262.AsyncYieldFlow
