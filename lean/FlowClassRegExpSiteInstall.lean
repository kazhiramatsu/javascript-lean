import FlowClassRegExpSiteExecute
import FlowClassRegExpContextRun

/-! An own species property is placed on the new holder before the holder
    becomes the constructor property of the original regexp. Resolve the
    well-known symbol first, even for a constructor whose body throws. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpMatch.SpeciesFlow
open Objects
open Flow (Runs)
open Flow.Effect (Implements)
open Flow.Linear (machine effect sequence fetch insist expectTrue Confirms)
open StringScripts (State World proto)
open StringScripts.StringFlow (V Code OutcomeCode fire fires allocate)
open StringFlags.FlagFlow (constructorTable constructor_models supplied supplied_models)
open AccessFlow (path path_effect resolves assign assign_effect)
open RegExpMatchAll (Matcher)
open Values (Text)
variable {A : Type} {call : Handler A} {eval : Callback A}
open RegExpContext.ContextFlow (Plan heapCell)
open SpeciesConstructor (ctorKey)
open StringFlags (Realm)

def snapshot (s : Site A) := (s,s.realm)

def register (p : Pattern) (body : A) : Plan (Site A) :=
  (heapCell.embed (allocate (proto 0))).bind fun i =>
  (heapCell.embed (path RegExpMatchReject.speciesKey)).bind fun _ =>
  (heapCell.embed constructorFunction).bind fun fn => .read fun u =>
    let h := u.heap.setNode i (proto 0 [(StringMatchIterator.species,.fresh (.object fn))])
    .write {u with heap := h} <|
      (heapCell.embed (assign literalId ctorKey (.object i))).bind fun _ =>
        .read fun r => .done ⟨r,some p,literalId,false,some (fn,body)⟩

theorem reserve (r : Realm) (o) :
    effect (heapCell.embed (allocate o)) r =
      some ((r.heap.allocate o).1,{r with heap := (r.heap.allocate o).2}) := rfl

theorem lookup (r : Realm) (ks) :
    Confirms r (heapCell.embed (path ks)) (resolve r.heap ks) := by
  rw [Confirms,Flow.Linear.Cell.embedded,path_effect]
  change Option.map (fun v : Unit × World => (v.1,{r with heap := v.2}))
    (if resolve r.heap ks then some ((),r.heap) else none) = _
  by_cases yes : resolve r.heap ks = true
  · rw [ite_eq_left yes,ite_eq_left yes]; rfl
  rw [ite_eq_right yes,ite_eq_right yes]; rfl

theorem enroll (r : Realm) :
    effect (heapCell.embed constructorFunction) r =
      some ((closure r.heap).1,{r with heap := (closure r.heap).2}) := rfl

theorem register_effect (p) (body : A) (r) :
    effect (register p body) r = (withFunction p r body).map snapshot := by
  rw [register,sequence,reserve]
  dsimp only [withFunction,Option.bind_eq_bind,Option.bind_some]
  rw [(lookup ..).thenDo]
  cases resolve (r.heap.allocate (proto 0)).2 RegExpMatchReject.speciesKey with
  | false => rfl
  | true =>
    rw [ite_eq_left rfl,sequence,enroll]
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rw [effect,effect,sequence,Flow.Linear.Cell.embedded,assign_effect]
    dsimp only [heapCell]
    generalize RegExpMatchReject.put _ _ _ _ = result
    cases result <;> rfl

end JsProof.Test262.RegExpMatch.SpeciesFlow
