import Test262TemporalShiftEdgeRead

/-!
Recover the original instant and local fields for all supported sources. A PlainDate uses midnight in UTC. For strings require a valid UTC stamp and check the wall-date limit before using its instant.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalShiftEdge
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Objects.Temporal.DayEdge (Receiver Local locate Located located)
open Objects.Temporal.ShiftEdge (Failed fails failed)
open TemporalDayEdge (Expr Evaluates evaluated point pointValid)
open TemporalLex (take Reader word string arrow)
open TemporalDefault (Amount)
open TemporalMonthOverflow (signed)
open TemporalTypes (negateDuration)
open GeneratorMeta (key ascii V)
open TemporalRound (Point Held Created)
open TemporalInvalid (Realm Site Ready)
open TemporalShiftError (Env site)
open TemporalStringPrecision (Bound bound)
variable {S : Type} {w u t z m : World S} {e : Env} {r : Realm} {b b' : Binding}
  {i j k h n fn : ObjectId} {a : Args} {d : Duration} {strict sub : Bool}
  {x : Receiver} {p : Local} {src : Origin} {q : Program}

def ofPlain : Payload → Option Int
  | .date day => some (day.utc {})
  | .dateTime day tm => some (day.utc tm)
  | _ => none

def decodeStamp (stamp : ISO.Bounds.Stamp) : Option Receiver :=
  match stamp.payload with
  | .zonedUTC ns => if stamp.zone = none ∧ stamp.valid = true then
      some ⟨ns,ISO.utcId⟩ else none
  | _ => none

def readSource : Origin → Option Receiver
  | .direct t zone => some ⟨t.value,zone⟩
  | .alias max zone => some ⟨-max.value,zone⟩
  | .convert v => (v.evaluate.bind ofPlain).map fun ns => ⟨ns,ISO.utcId⟩
  | .fromText s => (ISO.Bounds.read .zonedDateTime s).bind decodeStamp

inductive ValueOf : Origin → Receiver → Prop where
  | direct {t zone n} : Evaluates t n → ValueOf (.direct t zone) ⟨n,zone⟩
  | alias {t zone n} : Evaluates t n → ValueOf (.alias t zone) ⟨-n,zone⟩
  | convert {v : Input} {data ns} : v.evaluate = some data → ofPlain data = some ns →
      ValueOf (.convert v) ⟨ns,ISO.utcId⟩
  | fromText {s stamp ns} : ISO.Bounds.Decoded .zonedDateTime s .reject stamp →
      stamp.valid = true → stamp.payload = .zonedUTC ns → stamp.zone = none →
      ValueOf (.fromText s) ⟨ns,ISO.utcId⟩

theorem value (hit : readSource src = some x) : ValueOf src x := by
  cases src with
  | direct => cases hit; exact .direct (evaluated _)
  | alias => cases hit; exact .alias (evaluated _)
  | convert v =>
    rw [readSource] at hit
    cases data : v.evaluate with
    | none => rw [data] at hit; cases hit
    | some y =>
      rw [data] at hit
      change (ofPlain y).map _ = _ at hit
      cases seen : ofPlain y <;> rw [seen] at hit <;> cases hit
      exact .convert data seen
  | fromText s =>
    rw [readSource] at hit
    cases found : ISO.Bounds.read .zonedDateTime s with
    | none => rw [found] at hit; cases hit
    | some stamp =>
      rw [found] at hit
      change decodeStamp stamp = _ at hit
      rw [decodeStamp] at hit
      cases pay : stamp.payload <;> rw [pay] at hit <;> try solve | cases hit
      by_cases ok : stamp.zone = none ∧ stamp.valid = true
      · simp only [ok] at hit
        cases hit
        exact .fromText (ISO.Bounds.decoded found) ok.2 pay ok.1
      · simp only [ok,ite_false] at hit
        cases hit

def tryShift (b : Binding) (reject : Bool) (d : Duration) :=
  (readSource b.source).any fun x => (locate x).any fun p => fails p.civil reject d

structure Checked (b : Binding) (reject : Bool) (d : Duration) : Prop where
  proof : ∃ x p, ValueOf b.source x ∧ Located x p ∧ Failed p.civil reject d

theorem checked {reject : Bool} (ok : tryShift b reject d = true) : Checked b reject d := by
  rw [tryShift] at ok
  cases hit : readSource b.source with
  | none => rw [hit] at ok; cases ok
  | some x =>
    rw [hit] at ok
    change (locate x).any _ = true at ok
    cases pos : locate x with
    | none => rw [pos] at ok; cases ok
    | some p =>
      rw [pos] at ok
      exact ⟨x,p,value hit,located pos,failed ok⟩

end JsProof.Test262.TemporalShiftEdge
