import Test262TemporalZonedEventsZone

/-!
Keep both converted arguments of compare. Prove that the left bag
is exhausted before the right one is observed. For round, parse the
unused second options observer without querying its contents.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalZonedEvents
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
open TemporalFieldEvents (Fresh)
open TemporalDisplayEvents (reads)
open Rounding (interval signed Difference)
open Precision (Settings Fields)
open Options (Measure)

inductive Action where
  | compare (one two : Bag)
  | equals (i : Input) (other : Bag)
  | transition (i : Input) (options : Bag)
  | round (i : Input) (options unused : Bag)
  deriving Repr, Lean.ToExpr

def Action.name : Action → String
  | .compare .. => "compare"
  | .equals .. => "equals"
  | .transition .. => "getTimeZoneTransition"
  | .round .. => "round"

def Action.receiver : Action → Option (String × Input)
  | .compare .. => none
  | .transition i _ => some ("zdt",i)
  | .equals i _ | .round i .. => some ("instance",i)

def Action.proto (x : Action) := x.receiver.isSome

def Action.target (x : Action) : TemporalBuiltin.Target :=
  .method "ZonedDateTime" x.proto x.name

abbrev Tokens := TemporalLex.Tokens
abbrev lexAll := TemporalInvalid.lexAll

structure Program where
  call : Action
  log : Events
  deriving Repr, Lean.ToExpr

def source (i : Input) : Option Int := do
  let .zonedUTC x ← i.evaluate | none
  return x

def start (i : Input) (x : Int) :=
  i.evaluate = some (.zonedUTC x) ∧ i.Valid (.zonedUTC x)

theorem started {i x} (ok : source i = some x) : start i x := by
  obtain ⟨v,hit,h⟩ := Exact.next ok
  cases v <;> cases h
  exact ⟨hit,TemporalConstruct.valid hit⟩

def pairTrace (a b : Bag) (log : Events) :=
  verify a fields && verify b fields && checkLog (events a fields ++ events b fields) log

structure Both (a b : Bag) (log : Events) : Prop where
  first : Seen a fields (events a fields)
  second : Seen b fields (events b fields)
  ordered : ∃ left right, TemporalBagEvents.run a fields [] = some (left,events a fields) ∧
    TemporalBagEvents.run b fields (events a fields) = some (right,log)

theorem both {a b log} (ok : pairTrace a b log = true) : Both a b log := by
  rw [pairTrace,Bool.and_eq_true,Bool.and_eq_true] at ok
  have l := TemporalBagEvents.verifiedReads ok.1.1
  have r := TemporalBagEvents.verifiedReads ok.1.2
  rw [← log_eq ok.2]
  exact ⟨l,r,_,_,l.actual [],r.actual _⟩

def ready (log : Events) : Action → Bool
  | .compare a b => pairTrace a b log && (other a).isSome && (other b).isSome
  | .equals i b => trace b fields log && (source i).isSome && (other b).isSome
  | .transition i b => trace b transitionSteps log && (source i).isSome && (direction b).isSome
  | .round i b _ => trace b roundSteps log && (source i).any fun x => (round x b).isSome

def check (p : Program) := p.call.target.admitted && ready p.log p.call

end JsProof.Test262.TemporalZonedEvents
