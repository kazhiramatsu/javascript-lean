import Test262TemporalEraOrder

/-!
Each bound constructor ends in a Gregorian calendar tag. The
inline plain-month-day option and the base-spread forms use the
same test grammar and exact observer logs as TemporalInfinity.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
set_option maxHeartbeats 4200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalEra
open Objects Objects.Temporal
open TemporalConstruct (Input Literal)
open TemporalInvalid (Site Fixture)
open TemporalTypes (Part Bag)
open GeneratorMeta (ascii)
open Values (Text)

abbrev Tokens := TemporalInfinity.Tokens
abbrev lexAll := TemporalInfinity.lexAll
open TemporalLex (take)
open TemporalInfinity.Parser (binding base each choices start body done)

def parse (ts : Tokens) : Option Program := do
  let (b,t) ← binding ts
  let (xs,t) ← base t
  let t ← take [.lb,.word "Infinity",.comma,.minus,.word "Infinity",.rb] t
  let t ← each "inf" t
  let (opts,t) ← choices t
  let (s,_) ← start b t
  let p : Program := ⟨s,b,xs,opts⟩
  let t ← body p.point t
  let t ← if opts.isEmpty then some t else done t
  let [] ← done t | none
  return p

def Pass (strict : Bool) (effective : String) :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Verified strict p

theorem pass {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Pass strict (script strict src) :=
  ⟨ts,p,lexedWith _ bind comment tokens strict,parsed,verified ok strict⟩

end JsProof.Test262.TemporalEra
