import Test262TemporalRelativeRoundRun

/-!
The callback syntax fixes which direction receives each relative date,
the order of the destructured fields and both message templates.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalRelativeRound
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalInvalid (Realm Live Site)
open TemporalRound (Point Held Created Args)
open TemporalDelta (Row)
open TemporalTypes (negateDuration)
open TemporalBuiltin (ValueSlot PrototypeSlot Resolved resolved)
open Objects.Temporal.Options (Measure Field Step)
open Objects.Temporal.Rounding (Mode)
open GeneratorMeta (V ascii key guarded unpack)

abbrev Tokens := TemporalDelta.Tokens
abbrev lexAll := TemporalDelta.lexAll
open TemporalInfinity (mark)
open TemporalLex (take word string)
open TemporalDelta.Parser (rows bindings)

def arguments (forward : Bool) (ts : Tokens) : Option Tokens := do
  let t ← take [.word "TemporalHelpers",.dot,.word "assertDuration",.lp,.word "instance",.dot] ts
  let t ← if forward then some t else take [.word "negated",.lp,.rp,.dot] t
  let ref := if forward then "relativeToForwards" else "relativeToBackwards"
  take [.word "round",.lp,.lc,.word "smallestUnit",.comma,.word "relativeTo",.colon,.word ref,
    .comma,.word "roundingMode",.rc,.rp] t

def assertions (ts : Tokens) : Option Unit := do
  let t ← arguments true ts
  let pos := mark "rounds to ${smallestUnit} (roundingMode = ${roundingMode}, positive case)"
  let t ← take [.comma,.word "py",.comma,.word "pm",.comma,.word "pw",.comma,.word "pd",
    .comma,.word "ph",.comma,.word "pmin",.comma,.word "ps",.comma,.word "pms",
    .comma,.word "#pMicro",.comma,.word "pns",.comma,.word pos,.rp,.semi] t
  let t ← arguments false t
  let neg := mark "rounds to ${smallestUnit} (rounding mode = ${roundingMode}, negative case)"
  let [] ← take [.comma,.word "ny",.comma,.word "nm",.comma,.word "nw",.comma,.word "nd",
    .comma,.word "nh",.comma,.word "nmin",.comma,.word "ns",.comma,.word "nms",
    .comma,.word "#nMicro",.comma,.word "nns",.comma,.word neg,.rp,.semi,.rc,.rp,.semi] t | none
  return ()

def parse (ts : Tokens) : Option Program := do
  let (d,t) ← TemporalConstruct.construct (← take [.word "const",.word "instance",.eq] ts)
  let (a,t) ← TemporalConstruct.construct (← take [.semi,.word "const",.word "relativeToForwards",.eq] t)
  let (b,t) ← TemporalConstruct.construct (← take [.semi,.word "const",.word "relativeToBackwards",.eq] t)
  let (xs,t) ← rows 17 (← take [.semi,.word "const",.word "expected",.eq,.lb] t)
  let (id,t) ← string (← take [.word "const",.word "roundingMode",.eq] t)
  let t ← bindings (← take [.semi] t)
  assertions t
  return ⟨d,a,b,xs,id⟩

def Certified (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Verified strict p ∧
    ∃ d a b m z, Checked p d a b m ∧
      Executed strict exampleRealm 11 10 p d a b m exampleWorld z

theorem prove {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Certified strict (script strict src) := by
  have proof := verified ok strict
  refine ⟨_,_,lexedWith _ bind comment tokens strict,parsed,proof,?_⟩
  obtain ⟨d,a,b,m,valid,run⟩ := proof
  obtain ⟨z,exec⟩ := run _ _ _ _ _ here
  exact ⟨_,_,_,_,_,valid,exec⟩

end JsProof.Test262.TemporalRelativeRound
