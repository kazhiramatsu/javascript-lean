import FlowClassRegExpDotBody

/-! The array starts empty. Allocate each literal in turn and publish its
    identity before advancing to the next literal or getting the iterator. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpDot.DotFlow
open Objects
open Objects.Iteration
open Objects.RegExpDot (admitted)
open StringScripts (World State proto)
open StringScripts.StringFlow (Code V allocate)
open Flow (Runs)
open Flow.Linear (machine Confirms expectTrue sequence effect isolate)
open RegExpAttempt.AttemptFlow (assertion exact_test)
open RegExpMatch.AccessFlow (check_effect checked)

open RegExpArray.ArrayFlow (create create_effect)

def publish (i : ObjectId) (xs : List V) : Code Unit :=
  .read fun h => .write (h.setNode i (buffer xs)) (.done ())

def pair (x y : Literal) : Code ObjectId :=
  (allocate (buffer [])).bind fun i =>
    (create x.receiver).bind fun l =>
      (publish i [.object l.id]).bind fun _ =>
        (create y.receiver).bind fun r =>
          (publish i [.object l.id,.object r.id]).bind fun _ => .done i

theorem pair_effect (x y) : effect (pair x y) initial = some (array.1,source x y) := by
  rw [pair,sequence]
  change (some array >>= _) = _
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  rw [sequence,create_effect]
  change (some (left x) >>= _) = _
  have fst := (installed x y).firstReceiver.1
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  rw [fst,sequence]
  change (some ((),first x) >>= _) = _
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  rw [sequence,create_effect]
  change (some (right x y) >>= _) = _
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  rw [(installed x y).secondReceiver.1,sequence]
  rfl

def prepare (x y : Literal) : Code ObjectId :=
  (pair x y).bind fun i =>
    (RegExpMatch.AccessFlow.check ⟨i,IteratorObjects.iteratorKey,.object valuesId⟩).bind fun _ =>
      (allocate (proto owner)).bind fun j =>
        (RegExpMatch.AccessFlow.check ⟨j,IteratorObjects.nextKey,.object nextId⟩).bind fun _ => .done i

theorem ready (x y) : effect (prepare x y) initial = some (array.1,(iterator x y).2) := by
  rw [prepare,sequence,pair_effect]
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  erw [(check_effect ..).thenDo,ite_eq_left (checked.mpr (installed x y).getIterator),sequence]
  change (some (iterator x y) >>= _) = _
  dsimp only [Option.bind_eq_bind,Option.bind_some]
  erw [(check_effect ..).thenDo,ite_eq_left (checked.mpr (installed x y).getNext)]
  rfl

end JsProof.Test262.RegExpDot.DotFlow
