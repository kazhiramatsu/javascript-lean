import Test262TemporalOverflowReadRegulation

/-!
Dispatch preserves the evaluation boundary. Number rejection and invalid string parsing do not enter the options continuation. Reject overflow uses the value returned by the actual Get and string conversion. Successful results here are used only with accepted calendar inputs and checked vocabularies.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalOverflowRead
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Objects.Temporal.Observed
open Objects.Temporal.Options (Field ascii)
open TemporalInvalid (Realm Site Ready Live)
open TemporalDefault (Expect)
open TemporalLex (take Reader word string family arrow)
open TemporalTypes (TypeErrorInfo Global Fault Caught Clean Stored)
variable {S : Type} {w u t : World S} {r : Realm} {e : TypeErrorInfo} {i d a : ObjectId}
variable {f : Family} {s : Text} {b : Bag} {p : Program} {x : Series} {v : ISO.Reading}
variable {keys : List Field} {events : List Event} {opt : Setup}

inductive Argument where
  | string (s : Text)
  | number (n : Nat)
  | object (fields : TemporalTypes.Bag)

inductive Answer where
  | result (v : Payload)
  | error (kind : Fault)

abbrev Completion := Option (Answer × List Event)

def decode (f : Family) (text : Text) (k : ISO.Reading → Completion) : Completion :=
  match ISO.convert f text with
  | some v => k v
  | none => if failed f text then some (.error .range,[]) else none

def options (b : Bag) (f : Family) (k : Text → Answer) : Completion := do
  let (vs,events) ← TemporalObserved.unfoldReads b (order f) []
  let .primitive (.text s) ← lookupOverflow vs | none
  return (k s,events)
where lookupOverflow : List (Field × Objects.Value) → Option Objects.Value
  | [] => none
  | (k,v)::vs => if k = .overflow then some v else lookupOverflow vs

def after (f : Family) (record : TemporalTypes.Bag) (overflow : Text) : Answer :=
  match regulate record overflow with
  | none => .error .range
  | some _ =>
    match TemporalInlineOptions.factory f record with
    | none => .error .range
    | some v => .result v

def invoke (f : Family) (arg : Argument) (k : (Text → Answer) → Completion) : Completion :=
  match arg with
  | .string text => decode f text fun v => k (fun _ => .result v.payload)
  | .number _ => if calendar f then some (.error .type,[]) else none
  | .object record =>
    match TemporalTypes.scan record (TemporalTypes.order false f) with
    | some .proceed => k (after f record)
    | some .range => some (.error .range,[])
    | none => none

theorem Failed.before_reads (err : Failed f s) (k : (Text → Answer) → Completion) :
    invoke f (.string s) k = some (.error .range,[]) := by
  have bad : failed f s = true := by
    obtain ⟨g,goal,r,fields⟩ := err.component
    simp only [failed,goal,fields,Option.isNone_none,Bool.and_true]
    cases r with
    | hour hit high =>
      rw [invalid,ite_eq_left rfl,hit]
      exact decide_eq_true high
    | short hit high =>
      rw [invalid,ite_eq_right (by decide),ite_eq_left rfl,hit]
      exact decide_eq_true high
    | month g hit high =>
      rcases g with rfl|rfl|rfl <;>
        rw [invalid,ite_eq_right (by decide),ite_eq_right (by decide),
          ite_eq_left (by decide),hit] <;>
        exact decide_eq_true high
  have no : ISO.convert f s = none := by
    cases eq : ISO.convert f s with
    | none => rfl
    | some v => exact (err.impossible v (ISO.parsed eq)).elim
  rw [invoke,decode,no,bad]
  rfl

theorem Taking.run (ok : Taking b (order f) events) (k : Text → Answer) :
    options b f k = some (k (ascii "reject"),events) := by
  unfold options
  rw [ok.actual]
  have read : options.lookupOverflow (TemporalObserved.results b (order f)) =
      some (Entry.text (ascii "reject")).value := by
    have hit := ok.overflow
    unfold order Constrain.keys
    split <;> simp [TemporalObserved.results,options.lookupOverflow,hit]
  dsimp only [Bind.bind,Option.bind]
  rw [read]
  rfl

end JsProof.Test262.TemporalOverflowRead
