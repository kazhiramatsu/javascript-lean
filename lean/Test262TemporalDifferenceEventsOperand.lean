import Test262TemporalDifferenceEventsObserver

/-!
Difference methods use the ordinary factory conversion of their
other argument without passing along the difference options. Require
the same observable prefix even when the options argument is null.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalDifferenceEvents
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V ascii key)
open TemporalLex (Reader take word string endTest)
open TemporalInvalid (Realm Site Live Ready New MemberLookup Enters)
open TemporalBagEvents (Bag Scalar Events Hint Steps Reads events verify results checkLog log_eq)
open TemporalStringPrecision (Bound bound)
open TemporalTypes (Part TypeErrorInfo Global Caught)
open Rounding (Civil)
open Options (Measure Field)
open Carry (Params Config)
open TemporalDisplayEvents (reads)

open TemporalFieldEvents (Resolved computed resolved accessed accesses traced)

inductive Operand where
  | bag (b : Bag)
  | wrapped (w : Wrapper)
  deriving Repr, Lean.ToExpr

def convertOther (f : Family) (seen : Events) : Operand → Option Payload
  | .wrapped o => if f = .instant then stringObserver o seen else none
  | .bag b => if traced f false b seen then computed f false b else none

inductive Other (f : Family) (seen : Events) : Operand → Payload → Prop where
  | wrapped {w v} : f = .instant → StringInput w seen v → Other f seen (.wrapped w) v
  | fields {b v} : Reads b (accesses f false) (results b (accesses f false)) seen →
      Resolved f false b v → Other f seen (.bag b) v

variable {f : Family} {q : Operand} {seen : Events} {v : Payload}

theorem other (ok : convertOther f seen q = some v) : Other f seen q v := by
  cases q with
  | wrapped o =>
    rw [convertOther] at ok
    split at ok
    · exact .wrapped (by assumption) (stringInput ok)
    · cases ok
  | bag b =>
    rw [convertOther] at ok
    split at ok
    · exact .fields (accessed (by assumption)) (resolved ok)
    · cases ok

theorem Other.valid (h : Other f seen q v) : v.family = f ∧ v.valid = true := by
  cases h with
  | wrapped eq s => rw [eq]; exact s.source.valid
  | fields _ r => exact r.valid

end JsProof.Test262.TemporalDifferenceEvents
