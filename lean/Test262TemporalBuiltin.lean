import Test262TemporalBuiltinResult

set_option backward.match.sparseCases false
set_option maxRecDepth 12000

namespace JsProof.Test262.TemporalBuiltin
open Objects
open GeneratorMeta (ascii)
open ProtoRealm.Read (word take Reader)
open ProxyCall.Read (assertionEnd)
open IntrinsicVerify.Read (assertion bit)

abbrev Tokens := IntrinsicVerify.Tokens
def lexAll := IntrinsicVerify.lexAll

namespace Read
def opening : Reader (Option String)
  | ⟨.word "const",_⟩::ts => do
    let (x,t) ← word (← take [.lc] ts)
    return (some x,← take [.rc,.eq,.word "Temporal",.semi] t)
  | ts => some (none,ts)

def target (binding : Option String) (ts : Tokens) : Option (Target × Tokens) := do
  if let some x := binding then
    return (.instanceProto x,← take [.word x,.dot,.word "prototype"] ts)
  let (x,t) ← word (← take [.word "Temporal",.dot] ts)
  if let some t := take [.dot,.word "prototype",.dot] t then
    let (k,t) ← word t
    return (.method x true k,t)
  if let some t := take [.dot] t then
    let (k,t) ← word t
    return (.method x false k,t)
  return (if x == "Now" then .now else .ctor x,t)

def path : Target → List Runtime.Lexeme
  | .now => [.word "Temporal",.dot,.word "Now"]
  | .instanceProto x => [.word x,.dot,.word "prototype"]
  | .ctor x => [.word "Temporal",.dot,.word x]
  | .method x false k => [.word "Temporal",.dot,.word x,.dot,.word k]
  | .method x true k => [.word "Temporal",.dot,.word x,.dot,.word "prototype",.dot,.word k]

def string : Reader Values.Text
  | ⟨.str s,_⟩::t => some (s,t)
  | _ => none

def parent : Reader Bool
  | ⟨.word "Function",_⟩::t => some (true,t)
  | ⟨.word "Object",_⟩::t => some (false,t)
  | _ => none

def finalQuery (xs : List Runtime.Lexeme) (ts : Tokens) : Option (Query × Tokens) := do
  let t ← take assertion ts
  if let some t := take ([.word "typeof"] ++ xs ++ [.dot,.word "prototype",.comma]) t then
    let (text,t) ← string t
    return (.typeOf text,t)
  let t ← take (xs ++ [.dot]) t
  if let some t := take [.word "prototype",.comma,.word "undefined"] t then
    return (.read,t)
  let (b,t) ← bit (← take [.word "hasOwnProperty",.lp,.str (ascii "prototype"),.rp,.comma] t)
  return (.own b,t)
end Read

def parse (ts : Tokens) : Option Program := do
  let (binding,t) ← Read.opening ts
  let t ← take (assertion ++ [.word "Object",.dot,.word "isExtensible",.lp]) t
  let (s,t) ← Read.target binding t
  let (b,t) ← bit (← take [.rp,.comma] t)
  let xs := Read.path s
  let t ← take (assertion ++ [.word "Object",.dot,.word "prototype",.dot,.word "toString",
    .dot,.word "call",.lp] ++ xs ++ [.rp,.comma]) (← assertionEnd t)
  let (display,t) ← Read.string t
  let t ← take (assertion ++ [.word "Object",.dot,.word "getPrototypeOf",.lp] ++ xs ++
    [.rp,.comma]) (← assertionEnd t)
  let (parent,t) ← Read.parent t
  let t ← assertionEnd (← take [.dot,.word "prototype"] t)
  let (q,t) ← Read.finalQuery xs t
  let some [] := assertionEnd t | none
  return ⟨s,b,display,parent,q⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Verified strict p

theorem pass {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Pass strict (script strict src) :=
  ⟨ts,p,lexedWith _ bind comment tokens strict,parsed,verified ok strict⟩

end JsProof.Test262.TemporalBuiltin
