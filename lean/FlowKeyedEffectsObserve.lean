import FlowKeyedEffectsDrive

/-!
Materialize the answer using the updated receiver. A secondary array
check addresses that receiver even when the answer is a different Set.
Order and count comparisons read the same final effects.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.KeyedEffectsComposition
open Values Objects Flow.Linear KeyedEffects
open GeneratorMeta (V key flag num repack unpack guarded)
open KeyedGate (Trace)
open KeyedSet (Enough)
variable {s t : Effects} {e : Edit} {es more : List Edit} {v : V} {b : Bool}
  {a : KeyedTable.State} {i : ObjectId} {h u : World} {arg : Protocol} {x : Exercise}
  {obs : Observation} {r : Keyed.Record} {fuel : Nat} {xs ys : List Exercise}
  {p : KeyedEffects.Program} {strict helpers : Bool}


def matchesArray (a : KeyedTable.State) (i : ObjectId) (vs : List Datum) : Query.Op Unit :=
  (KeyedCombineComposition.spreadSet a i).bind fun actual =>
  insist (decide (actual = vs.map Objects.Value.primitive)) (.done ())

theorem array_eq (a : KeyedTable.State) (i : ObjectId) (vs : List Datum) :
    Query.eval (matchesArray a i vs) = array a i vs := by
  rw [matchesArray,Query.bind,KeyedCombineComposition.spread_eq,array]
  apply continue_eq;intro actual
  cases decide (actual = vs.map Objects.Value.primitive) <;> rfl

def checkAnswer (a : KeyedTable.State) (v : V) : Expected → Query.Op Unit
  | .bool b => insist (decide (v = flag b)) (.done ())
  | .array vs =>
    match v with
    | .object i => matchesArray a i vs
    | _ => .blocked "expected a Set"

theorem answer_eq (a : KeyedTable.State) (v : V) (e : Expected) :
    Query.eval (checkAnswer a v e) = answer a v e := by
  cases e with
  | bool b => rw [checkAnswer,answer];cases decide (v = flag b) <;> rfl
  | array vs =>
    cases v with
    | object => exact array_eq ..
    | _ => rfl

def second (obs : Observation) (a : KeyedTable.State) : Check → Query.Op Unit
  | .live vs => matchesArray a obs.base.receiver vs
  | .order es => insist (decide (obs.final.events = es)) (.done ())
  | .counts n m => insist (decide (obs.final.index = n ∧ obs.final.returns = m)) (.done ())

theorem second_eq (obs : Observation) (a : KeyedTable.State) (e : Check) :
    Query.eval (second obs a e) = secondary obs a e := by
  cases e with
  | live => exact array_eq ..
  | order es => rw [second,secondary];cases decide (obs.final.events = es) <;> rfl
  | counts n m =>
    rw [second,secondary];cases decide (obs.final.index = n ∧ obs.final.returns = m) <;> rfl

def exercise (fuel : Nat) (arg : Protocol) (x : Exercise) : Query.Op Unit :=
  (drive fuel arg x).bind fun obs =>
  (isolate obs.store (KeyedCombineComposition.publish obs.answer)).bind fun (v,t) =>
  (checkAnswer t v x.expected).bind fun _ => second obs t x.second

theorem exercise_eq (fuel : Nat) (arg : Protocol) (x : Exercise) :
    Query.eval (exercise fuel arg x) = (do
      let obs ← Query.eval (drive fuel arg x)
      let (v,t) := KeyedCombine.make obs.store obs.answer
      answer t v x.expected
      secondary obs t x.second) := by
  rw [exercise,Query.bind]
  apply continue_eq;intro obs
  rw [Query.bind,Query.run,KeyedCombineComposition.publish_eq]
  dsimp only [Bind.bind,Option.bind]
  rw [Query.bind,answer_eq,second_eq];rfl

theorem original (arg : Protocol) (x : Exercise) :
    Query.eval (exercise 132 arg x) = KeyedEffects.exercise arg x := by
  rw [exercise_eq,fixed_eq];rfl

theorem exercise_sound (ok : Trace (exercise fuel arg x) () () ()) : Observed arg x := by
  rw [Trace,Query.trace,exercise_eq] at ok
  obtain ⟨o,ran,rest⟩ := unpack ok
  obtain ⟨_,primary,last⟩ := unpack rest
  exact ⟨_,_,_,drive_sound ran,rfl,answer_iff.mp primary,secondary_iff.mp last⟩

theorem exercise_complete (ok : Observed arg x) :
    Enough fun n => Trace (exercise n arg x) () () () := by
  obtain ⟨obs,v,t,ran,made,primary,last⟩ := ok
  apply (drive_complete ran).map
  intro n got
  rw [Trace,Query.trace,exercise_eq,got]
  dsimp only [Bind.bind,Option.bind]
  rw [made]
  exact repack (answer_iff.mpr primary) (secondary_iff.mpr last)

end JsProof.Test262.KeyedEffectsComposition
