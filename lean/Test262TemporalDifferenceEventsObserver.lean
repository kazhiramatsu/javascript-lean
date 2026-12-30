import Test262TemporalDifferenceEventsAmount

/-!
The Instant programs pass the standalone toPrimitiveObserver.
The string hint selects toString. The reduction goes through the same
own accessor and callable projection as wrapped property values, but
does not include a Proxy get on a containing bag.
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

open TemporalBagEvents (State realm convert getLabel callLabel)

structure Wrapper where
  value : Text
  label : Text
  deriving Repr, Lean.ToExpr

def dummy : Bag := ⟨[],[],[]⟩

def Wrapper.labels (o : Wrapper) : Events :=
  let k := o.label ++ ascii ".toString"
  [getLabel k,callLabel k]

def Wrapper.initial (o : Wrapper) (prefixLog : Events) : State :=
  ⟨prefixLog,o.label,.primitive (.text o.value)⟩

def Rendered (o : Wrapper) (seen : Events) :=
  ∀ log, convert (realm dummy (o.initial log)) (.object 4) .text =
    some (.normal (.primitive (.text o.value)),realm dummy (o.initial (log ++ seen)))

theorem rendered (o : Wrapper) : Rendered o o.labels := by
  intro log
  let k := o.label ++ ascii ".toString"
  change some (Completion.normal (Objects.Value.primitive (.text o.value)),
    realm dummy (o.initial ((log ++ [getLabel k]) ++ [callLabel k]))) = _
  rw [List.append_assoc]
  rfl

def parseInstant (o : Wrapper) :=
  TemporalFieldEvents.extra .instant (.parsed o.value)

def stringObserver (o : Wrapper) (seen : Events) : Option Payload := do
  guard (checkLog o.labels seen)
  parseInstant o

structure StringInput (o : Wrapper) (seen : Events) (v : Payload) : Prop where
  read : Rendered o seen
  source : TemporalFieldEvents.Source .instant (.parsed o.value) v

theorem stringInput {o seen v} (h : stringObserver o seen = some v) : StringInput o seen v := by
  obtain ⟨_,log,good⟩ := Exact.next h
  rw [← log_eq (GeneratorMeta.guarded log)]
  exact ⟨rendered o,TemporalFieldEvents.extraChecked good⟩

end JsProof.Test262.TemporalDifferenceEvents
