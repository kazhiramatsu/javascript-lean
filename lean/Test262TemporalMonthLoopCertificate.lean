import Test262TemporalMonthLoopExecute

/-!
Tie both loop headers and the exact assertion to the execution proof. The same theorem covers strict and sloppy scripts.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalMonthLoop
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Objects.Temporal.Civil
open TemporalMerge (Params Calendars At)
open TemporalBoundary (Host Start)
open TemporalDay (Extension)
open TemporalMove (Context State make)
open TemporalLex (take)
open GeneratorMeta (V key)
open TopLevel (Env)
open CountedLoop (checks Increment value)
open TemporalChain (Global Write)
variable {S : Type} {r : Host} {p : Program} {fn i : ObjectId} {v : DateValue}
  {w t z : World S} {a b d : Calendars} {e f g : Env} {strict : Bool} {y m : Nat}

def Certified (strict : Bool) (effective : String) :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ Verified strict p

theorem prove {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Certified strict (script strict src) :=
  ⟨ts,p,lexedWith _ bind comment tokens strict,parsed,verified ok strict⟩

end JsProof.Test262.TemporalMonthLoop
