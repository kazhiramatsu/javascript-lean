import Test262RadixPoisonRun

/-! A single data method throws a newly constructed Test262Error.
Validate the lexical reference at every call and both restricted
productions (throw and the arrow) before asserting the effect. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.NumberRadix.Poison
open ProtoRealm.Read (take word)

abbrev Tokens := NumberRadix.Tokens
abbrev lexAll := NumberRadix.lexAll

def expect : String → Option Expect
  | "Test262Error" => some .harness
  | "TypeError" => some .typeError
  | "RangeError" => some .rangeError
  | _ => none

def declaration (ts : Tokens) : Option (String × Tokens) := do
  let (s,t) ← word (← take [.word "var"] ts)
  guard (Realm.scriptIdentifier s)
  let ⟨.word "new",false⟩ :: t ←
    take [.eq,.lc,.word "valueOf",.lp,.rp,.lc,.word "throw"] t | none
  return (s,← take [.word "Test262Error",.lp,.rp,.semi,.rc,.rc,.semi] t)

def request (s : String) (ts : Tokens) : Option (Request × Tokens) := do
  let (name,t) ← word (← take [.word "assert",.dot,.word "throws",.lp] ts)
  let e ← expect name
  let ⟨.arrow,false⟩ :: ⟨.lc,_⟩ :: t ← take [.comma,.lp,.rp] t | none
  let (x,t) ← NumberRadix.Read.target t
  let t ← take [.dot,.word "toString",.lp,.word s,.rp,.semi,.rc,.rp,.semi] t
  return (⟨x,e⟩,t)

def requests (s : String) : Nat → Tokens → Option Program
  | _,[] => some []
  | 0,_ => none
  | fuel+1,ts => do
    let (q,t) ← request s ts
    return q :: (← requests s fuel t)

def parse (ts : Tokens) : Option Program := do
  let (s,t) ← declaration ts
  requests s t.length t

def probe (body : String) : Option Bool := do
  let .ok ts := lexAll body | none
  return check (← parse ts)

def Pass (strict : Bool) (effective : String) :=
  ∃ header body ts p, effective = script strict (header ++ body) ∧
    headerOK header = true ∧ Lex.Scanned false (bytes body) ts ∧
    parse ts = some p ∧ Verified p

theorem pass {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (lex : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Pass strict (script strict src) :=
  ⟨header,body,ts,p,congrArg (script strict) bind,comment,lexed lex,parsed,verified.mp ok⟩

end JsProof.Test262.NumberRadix.Poison
