import Test262IntlBrandRun

set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.IntlBrand
open Objects
open GeneratorMeta (key ascii num flag str V)
open IntrinsicOwn (HasSlot Reads)
open Objects.Iteration

abbrev Tokens := Runtime.Tokens
def lexAll := IntlGetter.lexAll

namespace Read
open ProtoRealm.Read (take word)
open JsProof.Test262.Runtime (Lexeme)

def method (ts : Tokens) : Option (Site × Tokens) := do
  let (alias,t) ← word ts
  let t ← take [.eq,.word "Intl",.dot] t
  let (owner,t) ← word t
  let t ← take [.dot,.word "prototype",.dot,.word alias,.semi] t
  let t ← take (IntrinsicVerify.Read.assertion ++ [.word "typeof",.word alias,.comma,
    .str (ascii "function"),.rp,.semi]) t
  return (⟨owner,alias,false,false⟩,t)

def site (ts : Tokens) : Option (Site × Tokens) := do
  let t ← take [.word "const"] ts
  let some u := take [.word "propdesc",.eq,.word "Object",.dot,.word "getOwnPropertyDescriptor",
    .lp,.word "Intl",.dot] t | method t
  let (owner,u) ← word u
  let (name,u) ← IntrinsicOwn.Read.ascii (← take [.dot,.word "prototype",.comma] u)
  let u ← take [.rp,.semi] u
  if let some v := take [.word "if",.lp,.word "propdesc",.word "!==",.word "undefined",
    .rp,.lc] u then return (⟨owner,name,true,true⟩,← IntlGetter.Read.lastBlock v)
  return (⟨owner,name,true,false⟩,u)

def callee (s : Site) (ts : Tokens) : Option Tokens := do
  let ⟨.arrow,false⟩ :: t ← take [.word "assert",.dot,.word "throws",.lp,
    .word "TypeError",.comma,.lp,.rp] ts | none
  let t ← take [.word s.binding] t
  let t ← if s.getter then take [.dot,.word "get"] t else some t
  take [.dot,.word "call",.lp] t

def item (s : Site) : Input → List Lexeme
  | .undefined => [.word "undefined"]
  | .null => [.word "null"]
  | .truth => [.word "true"]
  | .string => [.str []]
  | .symbol => [.word "Symbol",.lp,.rp]
  | .one => [.number 1]
  | .object => [.lc,.rc]
  | .constructor => [.word "Intl",.dot,.word s.owner]
  | .prototype => [.word "Intl",.dot,.word s.owner,.dot,.word "prototype"]

def argument : List Lexeme := [.comma,.lc,.word "years",.colon,.number 2,.rc]

def calls (s : Site) (years : Bool) : List Input → Tokens → Option Body
  | [],[] => some (.calls years)
  | [],_::_ => none
  | x::xs,t => do
    let t ← take (item s x) (← callee s t)
    let t ← if years then take argument t else some t
    let ⟨.str _,_⟩ :: t ← take [.rp,.comma] t | none
    calls s years xs (← take [.rp,.semi] t)

def iteration (s : Site) (ts : Tokens) : Option Body := do
  let t ← take [.word "const",.word "invalidValues",.eq,.lb] ts
  let values := inputs.filter fun x => x != .constructor
  let t ← take (values.flatMap fun x => item s x ++ [.comma]) t
  let t ← take [.rb,.semi,.word "for",.lp,.word "const",.word "invalidValue",.word "of",
    .word "invalidValues",.rp,.lc] t
  let [] ← take [.word "invalidValue",.rp,.rp,.semi,.rc] (← callee s t) | none
  return .iteration
end Read

def parse (ts : Tokens) : Option Program := do
  let (s,t) ← Read.site ts
  if let some body := Read.iteration s t then return ⟨s,body⟩
  guard (!s.getter)
  let body ← Read.calls s false inputs t <|> Read.calls s true inputs t
  return ⟨s,body⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Verified strict p

theorem pass {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Pass strict (script strict src) :=
  ⟨ts,p,lexedWith _ bind comment tokens strict,parsed,verified strict ok⟩

end JsProof.Test262.IntlBrand
