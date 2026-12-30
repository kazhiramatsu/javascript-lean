import Test262TemporalShiftErrorInvoke

/-!
Execute the read and its conversion before the arithmetic guard. For any incoming event prefix, the resulting exception carries precisely the extended log and a fresh error identity.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalShiftError
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Objects.Temporal.ShiftError
open TemporalConstruct (Input Literal)
open TemporalInvalid (Realm Site Ready Live)
open TemporalLex (take Reader word string Tokens)
open Objects.Temporal.Observed
open Objects.Temporal.Options (Field ascii)
open GeneratorMeta (key V)
open TemporalObserved (Handles Installed install critical critical_get)
variable {S : Type} {r : Realm} {f : Family} {w u t z : World S} {strict reject sub : Bool}
variable {a i j k h : ObjectId} {x y : Input} {b : Bag} {p : Program} {trial : Trial}
variable {v : Payload} {d : Duration} {es : List Event} {s : Text}
open TemporalBuiltin.Example (box owner)
open TemporalStringPrecision (Bound bound)
variable {e : Env} {q : World S} {n m : ObjectId}

theorem rejected (h : Fails sub reject d v) : fails sub reject d v = true := by
  cases h with
  | date mode day => rw [fails,mode,day.invalid]; rfl
  | clock bad => rw [fails,bad.invalid]; rfl
  | units wrong => rw [fails,ite_eq_left wrong]
  | first good invalid => rw [fails,ite_eq_right good,invalid]; rfl
  | instant only invalid => rw [fails,ite_eq_left only,invalid]; rfl
  | @calendar ns a date mode origin _ _ day =>
    rw [fails,ite_eq_right date,origin]
    dsimp only
    rw [mode,day.invalid]; rfl

def decode : V → Option Bool
  | .primitive (.text x) =>
    if x = text true then some true else if x = text false then some false else none
  | _ => none

theorem decoded (reject : Bool) : decode (Entry.text (text reject)).value = some reject := by
  cases reject <;> kernel_rfl

def execute (r : Realm) (sub : Bool) (w : World S) (j k : ObjectId) (b : Bag)
    (log : List Event) : Option ((Objects.Completion V × World S) × List Event) := do
  let v ← w.internal j
  let .duration d ← w.internal k | none
  let (val,after) ← critical b log .overflow
  let reject ← decode val
  guard (fails sub reject d v)
  return (TemporalInvalid.raiseRange r w,after)

theorem ordered (ok : Invocation strict e p x trial reject a h i j k w u t)
    (policy : Policy p reject) (log : List Event) :
    ∃ err, execute (e.here trial.sub) trial.sub u j k p.bag log =
      some ((.throwValue (.object err),t),log ++ events reject) ∧ u.heap.node err = none := by
  obtain ⟨v,d,first,second,_,_,failure⟩ := ok.arithmetic
  obtain ⟨err,raised,fresh,_⟩ := ok.caught
  refine ⟨err,?_,fresh⟩
  rw [execute,first,second]
  dsimp only [Bind.bind,Option.bind]
  rw [policy.reads]
  dsimp only [Bind.bind,Option.bind]
  rw [decoded]
  dsimp only [Bind.bind,Option.bind]
  rw [rejected failure,raised]
  rfl

end JsProof.Test262.TemporalShiftError
