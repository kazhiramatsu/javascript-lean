import Test262TemporalShiftSeriesArgument

/-!
Extract evidence for the indexed receiver, exact duration and helper
readback. Date, date-time and year-month use the omitted overflow
argument. A successful call cannot return its own receiver.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalShiftSeries
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalLex (take Reader word string)
open TemporalInvalid (Live Site Realm)
open TemporalHelpers (Helper)
open TemporalTypes (Bag Part Clean Access duration durationKeys negateDuration)
open TemporalDurationString (Stored Make allocate fresh lookup Env)
open TemporalDurationTables (site Advanced step advanced)
open TemporalStringPrecision (Bound bound)
open GeneratorMeta (key ascii V)
variable {S : Type} {w t u z h : World S} {r : Realm} {e : Env} {g f : Family}
variable {x y : Payload} {a : Init} {d : Duration} {i j k l : ObjectId} {strict sub : Bool}
variable {b : Base} {arg : Operand} {q : Query} {p : Program} {xs : Bag} {text : Text}
open TemporalBuiltin (ValueSlot PrototypeSlot Resolved resolved)
variable {m : Host}
open TemporalDurationString (reserve)
variable {loc : Locations} {name : String} {val : V}

structure Answer (f : Family) (e : Env) (q : Query)
    (x : Payload) (d : Duration) (y : Payload) : Prop where
  admitted : (site f q.call.sub).target.admitted = true
  helper : q.fn.family = f
  base : q.call.receiver.eval f e = some x
  family : x.family = f
  operand : q.call.arg.eval f e = some d
  valid : negatable q.call.sub d = true
  shift : Advanced q.call.sub d x y
  fields : TemporalHelpers.Matches y q.fn q.expected

theorem accepted (ok : q.pass f e = true) : ∃ x d y, Answer f e q x d y := by
  rw [Query.pass,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨method,helper⟩,tests⟩ := ok
  cases first : q.call.receiver.eval f e <;> rw [first] at tests
  · cases tests
  rename_i x
  rw [Option.any_some,Bool.and_eq_true,decide_eq_true_eq] at tests
  obtain ⟨family,tests⟩ := tests
  cases second : q.call.arg.eval f e <;> rw [second] at tests
  · cases tests
  rename_i d
  rw [Option.any_some,Bool.and_eq_true] at tests
  obtain ⟨valid,tests⟩ := tests
  cases move : step q.call.sub d x <;> rw [move] at tests
  · cases tests
  exact ⟨x,d,_,method,helper,first,family,second,valid,advanced move,
    TemporalHelpers.matches_check tests⟩

def ResultBound (strict : Bool) (result : Option String) (j : ObjectId) :=
  ∀ n, result = some n → Bound strict n (.object j)

def DefaultPolicy (f : Family) :=
  f = .date ∨ f = .dateTime ∨ f = .yearMonth → TemporalLargeShift.Implicit

theorem defaults (f : Family) : DefaultPolicy f :=
  fun _ => ⟨Constrain.accepted _,Constrain.defaults _⟩

theorem distinct (held : Stored r w i x) (made : Make r w y j t) : i ≠ j := by
  intro same
  have missing := made.created.2.1
  rw [← same,held.node] at missing
  cases missing

end JsProof.Test262.TemporalShiftSeries
