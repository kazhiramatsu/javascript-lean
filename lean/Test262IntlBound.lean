import Test262IntlBoundRun

/-! The local alias, the family and the accessed property are determined
by the initializer. Every subsequent assertion must reference that alias. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
set_option maxHeartbeats 1000000
namespace JsProof.Test262.IntlBound
open Objects Objects.Intl.Bound
open GeneratorMeta (V key ascii str flag)

abbrev Tokens := Runtime.Tokens
def lexAll := IntlBuiltin.lexAll

namespace Read
open ProtoRealm.Read (take word)
open JsProof.Test262.Runtime (Lexeme)

def family : String → Option Service
  | "Collator" => some .collator
  | "NumberFormat" => some .number
  | "DateTimeFormat" => some .date
  | _ => none

def init (ts : Tokens) : Option (Program × Tokens) := do
  if let some t := take [.word "new",.word "Intl",.dot] ts then
    let (name,t) ← word t
    let s ← family name
    let t ← take [.lp,.rp,.dot,.word s.key] t
    return (⟨s,.instance⟩,t)
  let t ← take [.word "Object",.dot,.word "getOwnPropertyDescriptor",.lp,.word "Intl",.dot] ts
  let (name,t) ← word t
  let s ← family name
  let t ← take [.dot,.word "prototype",.comma,.str (ascii s.key),.rp,.dot,.word "get"] t
  return (⟨s,.descriptor⟩,t)
end Read

def parse (ts : Tokens) : Option Program := do
  let (name,t) ← ProtoRealm.Read.word (← ProtoRealm.Read.take [.word "var"] ts)
  let (p,t) ← Read.init (← ProtoRealm.Read.take [.eq] t)
  guard (name = alias p.service)
  let t ← ProtoRealm.Read.take ([.semi] ++ IntlBuiltin.Read.tag ++ [.word name]) t
  IntlBuiltin.Read.functionAssertions true [.word name] t
  return p

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Verified strict p

theorem pass {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Pass strict (script strict src) :=
  ⟨ts,p,lexedWith _ bind comment tokens strict,parsed,verified ok strict⟩

end JsProof.Test262.IntlBound
