import Test262TemporalOverrideRun

/-!
Check both unmodified local logs, the exact target and callee, and
the anonymous function returned on the same line as return. Both
diagnostics and the expected constructor come from the source.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 23000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalOverride
open Objects Objects.Temporal
open Values (Text)
open GeneratorMeta (V key str ascii)
open TemporalNow.Fixture (prop)

abbrev Tokens := TemporalLex.Tokens
abbrev lexAll := TemporalLex.lexAll

open TemporalLex (string take family)
def push (ts : Tokens) : Option (Text × Tokens) := do
  let (message,t) ← string (← take [.word "actual",.dot,.word "push",.lp] ts)
  return (message,← take [.rp,.semi] t)

def parse (ts : Tokens) : Option Program := do
  let t ← take [.word "const",.word "actual",.eq,.lb,.rb,.semi,
    .word "const",.word "expected",.eq,.lb,.rb,.semi,
    .word "Object",.dot,.word "defineProperty",.lp,.word "Temporal",.dot,.word "PlainDateTime",
    .dot,.word "prototype",.comma,.str (ascii "toPlainTime"),.comma,.lc,
    .word "get",.lp,.rp,.lc] ts
  let (a,t) ← push t
  let ⟨.js (.word "function"),false⟩::t ← take [.word "return"] t | none
  let (b,t) ← push (← take [.lp,.rp,.lc] t)
  let t ← take [.rc,.semi,.rc,.comma,.rc,.rp,.semi,.word "const",.word "result",.eq,
    .word "Temporal",.dot,.word "Now",.dot,.word "plainTimeISO",.lp] t
  let (z,t) ← string t
  let (f,t) ← family (← take [.rp,.semi,.word "assert",.dot,.word "sameValue",.lp,
    .word "result",.word "instanceof"] t)
  let [] ← take [.comma,.word "true",.rp,.semi,.word "assert",.dot,.word "compareArray",.lp,
    .word "actual",.comma,.word "expected",.rp,.semi] t | none
  return ⟨a,b,z,f⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Verified strict p

theorem pass {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Pass strict (script strict src) :=
  ⟨ts,p,lexedWith _ bind comment tokens strict,parsed,verified ok strict⟩

end JsProof.Test262.TemporalOverride
