import Test262TemporalTextRead

set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.TemporalText
open Objects.Temporal
open TemporalLex (take family)
open TemporalInvalid (Fixture)

namespace Read

def localFixture (ts : Tokens) : Option (Int × Tokens) := do
  let t ← take [.word "const",.word "instance",.eq,.word "new"] ts
  let (f,t) ← family t
  guard (f = .zonedDateTime)
  let (.big n,t) ← TemporalConstruct.literal (← take [.lp] t) | none
  return (n,← take [.comma,.word "expectedZone",.rp,.semi] t)

def call (b : Option Fixture) (localNs : Option Int) (ts : Tokens) : Option (Action × Tokens) := do
  let t ← take [.word "const",.word "result",.eq] ts
  if let some n := localNs then
    return (.localEquals n,← take [.word "instance",.dot,.word "equals",.lp,.word "arg",.rp,.semi] t)
  if let some (f,t) := family t then
    if let some t := take [.dot,.word "compare",.lp,.word "arg",.comma,.word "arg",.rp,.semi] t then
      return (.selfCompare f,t)
    return (.fromString f,← take [.dot,.word "from",.lp,.word "arg",.rp,.semi] t)
  let (s,_,t) ← TemporalInvalid.Read.site b t
  guard s.op.proto
  return (.member s.family s.op,← take [.semi] t)

def comparison (b : Fixture) (left : Bool) (ts : Tokens) : Option (Expect × Tokens) := do
  let t ← take [.word "assert",.dot,.word "sameValue",.lp] ts
  let (f,t) ← family t
  guard (f = b.input.family)
  let (x,y) := if left then ("arg",b.name) else (b.name,"arg")
  let t ← take [.dot,.word "compare",.lp,.word x,.comma,.word y,.rp,.comma] t
  let (.integer n,t) ← expected t | none
  return (.sign n,← message t)

def body (b : Option Fixture) (triples : Bool) (ts : Tokens) :
    Option (Action × Expect × Option Expect × Tokens) := do
  let fresh := localFixture ts
  if fresh.isSome then guard (triples && b.isNone)
  if let some (op,t) := call b (fresh.map Prod.fst) ((fresh.map Prod.snd).getD ts) then
    let (first,t) ← helper t <|> same triples t
    return (op,first,none,t)
  let some other := b | none
  let (first,t) ← comparison other true ts
  let (second,t) ← comparison other false t
  return (.both other.input.family,first,some second,t)

end Read

def parse (ts : Tokens) : Option Program := do
  let (b,early,xs,t) ← Read.setup ts
  let (triples,t) ← Read.callback t
  let (op,first,second,t) ← Read.body b triples t
  let [] ← take [.rc,.rp,.semi] t | none
  return ⟨b,early,triples,xs,op,first,second⟩

end JsProof.Test262.TemporalText
