import Test262TemporalNewRequiredRun

/-!
Only a direct call in the assert.throws arrow is admitted. The
delimiter and line terminator checks keep construct expressions,
alternate expectations and additional effects out of this profile.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalNewRequired
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V ascii key)
open TemporalInvalid (Realm Site)
open TemporalTypes (TypeErrorInfo Global)
open TemporalLex (take word arrow family Reader)
open Objects.Temporal.NewRequired (Stops rejected)

abbrev Tokens := TemporalLex.Tokens
abbrev lexAll := TemporalLex.lexAll

def parse (ts : Tokens) : Option Program := do
  let t ← take [.word "assert",.dot,.word "throws",.lp,.word "TypeError",.comma,.lp,.rp] ts
  let (f,t) ← family (← arrow t)
  let (xs,t) ← TemporalConstruct.argumentList 11 (← take [.lp] t)
  let [] ← TemporalLex.endTest t | none
  return ⟨f,xs⟩

def Certified (strict : Bool) (effective : String) :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Verified strict p ∧
    ∃ t, Executed strict TemporalInvalid.Example.realm ⟨8,9⟩ p (world p.family) t

theorem prove {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Certified strict (script strict src) := by
  have proof : Verified strict p := verified ok strict
  exact ⟨ts,p,lexedWith _ bind comment tokens strict,parsed,proof,realized proof⟩

end JsProof.Test262.TemporalNewRequired
