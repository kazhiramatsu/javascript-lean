import Test262TemporalInfinityLex

/-!
Read the for-of binding pattern over the dense invalidStrings array. A line terminator after the optional instance constructor
can terminate its declaration before the next const. A diagnostic template
may substitute the already initialized string in the second binding.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 1400000
set_option maxRecDepth 24000
namespace JsProof.Test262.TemporalRejectLoop
open Objects Objects.Temporal
open Values (Text)
open TemporalInvalid (Realm Site Row Fixture Attempt Shared Live)
open GeneratorMeta (ascii key V)

abbrev Tokens := TemporalLex.Tokens
abbrev lexAll := TemporalInfinity.lexAll
abbrev Program := TemporalInvalid.Program
abbrev check := TemporalInvalid.check

namespace Parser
open TemporalLex (take word arrow)
open TemporalInfinity (mark)

def optional (ts : Tokens) : Option (Option Fixture × Tokens) := do
  if let some t := take [.word "const",.word "instance",.eq] ts then
    let (x,t) ← TemporalConstruct.construct t
    if let some u := take [.semi] t then return (some ⟨"instance",x⟩,u)
    guard (t.head?.any (·.line))
    return (some ⟨"instance",x⟩,t)
  return (none,ts)

def diagnostic (s : String) :=
  [""," (first argument)"," (second argument)"].any fun suffix =>
    s == mark ("${description} not allowed in time string" ++ suffix)

def assertion (b : Option Fixture) (ts : Tokens) :
    Option (Site × Attempt × Tokens) := do
  let t ← take [.word "assert",.dot,.word "throws",.lp,.word "RangeError",.comma,.lp,.rp] ts
  let (site,a,t) ← TemporalInvalid.Read.site b (← arrow t)
  let (label,t) ← word (← take [.comma] t)
  guard (diagnostic label)
  return (site,a,← take [.rp,.semi] t)

def pairs (ts : Tokens) : Option (List Row × Tokens) := do
  let t ← take [.word "const",.word "invalidStrings",.eq,.lb] ts
  let (rows,t) ← TemporalInvalid.Read.rows 65 t
  let t ← take [.word "for",.lp,.word "const",.lb,.word "arg",.comma,.word "description",
    .rb,.word "of",.word "invalidStrings",.rp,.lc] t
  return (rows,t)

end Parser

def parse (ts : Tokens) : Option Program := do
  let (b,t) ← Parser.optional ts
  let (xs,t) ← Parser.pairs t
  let (site,one,t) ← Parser.assertion b t
  if let some [] := TemporalLex.take [.rc] t then
    return ⟨site,b,b.isSome,true,xs,[one]⟩
  let (other,two,t) ← Parser.assertion b t
  guard (site.family = other.family ∧ site.op = other.op)
  let [] ← TemporalLex.take [.rc] t | none
  return ⟨site,b,b.isSome,true,xs,[one,two]⟩

end JsProof.Test262.TemporalRejectLoop
