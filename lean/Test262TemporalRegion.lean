import Test262TemporalRegionDirect

/-!
A single literal, a run of named results, or mixed lists including
malformed offsets. Require the whole Script to be consumed. The
calendar and timeZoneId assertions cannot be swapped.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalRegion
open Objects Objects.Temporal
open Values (Text)
open GeneratorMeta (V key str ascii)
open TemporalInvalid (text)
open TemporalZone (Realm Aux Live Action Block Form)
open Region (Clock payload)

abbrev Tokens := TemporalZone.Tokens
abbrev lexAll := TemporalZone.lexAll

inductive Program where
  | direct (p : Direct)
  | group (bs : List Block)
  deriving Lean.ToExpr

open TemporalLex (take string)
def direct (ts : Tokens) : Option Direct := do
  let t ← take [.word "const",.word "zdt",.eq] ts
  let (.zonedDateTime,t) ← TemporalNow.Read.method t | none
  let (v,t) ← string (← take [.lp] t)
  let (.instanceOf f,t) ← TemporalNow.Read.claim "zdt" (← take [.rp,.semi] t) | none
  let (.literal .calendar c,t) ← TemporalNow.Read.claim "zdt" t | none
  let (.literal .zone z,[]) ← TemporalNow.Read.claim "zdt" t | none
  return ⟨v,f,c,z⟩

def parse (ts : Tokens) : Option Program := do
  if let some p := direct ts then return .direct p
  if let some bs := TemporalZone.parse ts then return .group bs
  let t ← take [.word "let"] ts
  let bs ← TemporalZone.Read.more ["result1","result2","result3","result4","result5"] t
  guard (!bs.isEmpty)
  return .group bs

def check : Program → Bool
  | .direct p => p.check
  | .group bs => blocks bs

def Verified (s : Bool) : Program → Prop
  | .direct p => Direct.Verified s p
  | .group bs => Ran s bs

theorem verified {p : Program} (ok : check p = true) (s : Bool) : Verified s p := by
  cases p with
  | direct p => exact Direct.verified ok s
  | group bs => exact ran ok s

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Verified strict p

theorem pass {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Pass strict (script strict src) :=
  ⟨ts,p,lexedWith _ bind comment tokens strict,parsed,verified ok strict⟩

end JsProof.Test262.TemporalRegion
