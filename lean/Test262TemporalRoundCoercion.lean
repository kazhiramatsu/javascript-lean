import Test262TemporalRoundCoercionRun
import Test262TemporalCoercion

/-!
Read both assertion callbacks, including their field vectors or exact BigInt epoch. Each description must come from the matching parameter.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalRoundCoercion
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalInvalid (Realm Site Enters MemberLookup)
open TemporalPrecision (Seen Bag)
open TemporalStepRound (Expected Matches matchesResult matched)
open TemporalRound (Point Held Created)
open TemporalCoercion (Context Provided Numeric InputCase casesInOrder Stopped)
open TemporalTypes (Fault TypeErrorInfo)
open TemporalRoundUnits (Added)
open GeneratorMeta (V ascii key)

variable {S : Type} {r : Realm} {e : TypeErrorInfo} {w t u v z : World S}
  {i j k fn : ObjectId} {p : Point} {y : Payload} {c : InputCase}
  {strict : Bool} {x : V}

abbrev Tokens := TemporalLex.Tokens
abbrev lexAll := TemporalCoercion.lexAll
open TemporalLex (take arrow word string)

def answer (ts : Tokens) : Option (Expected × Tokens) := do
  let t ← arrow (← take [.comma,.lp,.word "result",.comma,.word "descr",.rp] ts)
  if let some t := take [.word "assert",.dot,.word "sameValue",.lp,.word "result",.dot,
      .word "epochNanoseconds",.comma] t then
    let (.big n,t) ← TemporalConstruct.literal t | none
    return (.epoch n,← take [.comma,.word "descr",.rp] t)
  let (method,t) ← word (← take [.word "TemporalHelpers",.dot] t)
  let h ← ([.time,.dateTime,.duration] : List TemporalHelpers.Helper).find? (fun h => h.name == method)
  let (fields,t) ← TemporalText.Read.many h.arity (← take [.lp,.word "result"] t)
  return (.fields h fields,← take [.comma,.word "descr",.rp] t)

def parse (ts : Tokens) : Option Program := do
  let (a,t) ← TemporalOptions.Read.binding ts
  let t ← arrow (← take [.word "TemporalHelpers",.dot,.word "checkRoundingIncrementOptionWrongType",
    .lp,.lp,.word "roundingIncrement",.rp] t)
  let (unit,t) ← string (← take [.word a.name,.dot,.word "round",.lp,.lc,.word "smallestUnit",.colon] t)
  let (one,t) ← answer (← take [.comma,.word "roundingIncrement",.rc,.rp] t)
  let (two,t) ← answer t
  let [] ← take [.rp,.semi] ((take [.comma] t).getD t) | none
  return ⟨a.input,a.name,unit,one,two⟩

def Certified (strict : Bool) (effective : String) :=
  ∃ ts b, LexedWith lexAll strict effective ts ∧ parse ts = some b ∧
    Verified strict b ∧ ∃ z, Executed strict TemporalDurationReject.Example.realm ⟨8,9⟩ 11 b
      (TemporalCoercion.realmWorld b.site) z

theorem prove {src header body : String} {ts : Tokens} {b : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some b)
    (ok : check b = true) (strict : Bool) : Certified strict (script strict src) := by
  have v := verified ok strict
  exact ⟨ts,b,lexedWith _ bind comment tokens strict,parsed,v,realized v⟩

end JsProof.Test262.TemporalRoundCoercion
