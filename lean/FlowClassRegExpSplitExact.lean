import FlowClassRegExpSplitEntry

/-! The executable setup requires an own data constructor as well as a
    successful ordinary access. The guard never installs a species on an
    inherited constructor. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpSplitDynamic.SplitFlow
open Objects
open Flow (Runs)
open Flow.Linear (machine effect sequence fetch insist expectTrue Confirms)
open Flow.Linear.Query (Reads)
open Flow.Linear.Gate (receiving changed)
open Flow.Linear.Commands (receipt)
open StringScripts (World State proto)
open StringScripts.StringFlow (V Code OutcomeCode fire fires allocate raise)
open RegExpClosures (write localVar read_back)
open RegExpMatch.AccessFlow (path path_effect resolves)
open Values (Text Datum)

open RegExpSplitSite (onHolder install)
open SpeciesConstructor (ctorKey)
open RegExpMatch.AccessFlow (assign_effect)

def ownOwner (i : ObjectId) : Code ObjectId := .read fun h =>
  fetch (h.node i) fun o =>
    match o.own ctorKey with
    | some (.data (.object j) _ _ _) =>
      (path (onHolder i j false).path).bind fun _ => .done j
    | _ => .blocked "missing own data constructor"

theorem place_effect (i j h) : effect
    (((path (onHolder i j false).path).bind fun _ => .done j).bind place) h =
      install i j h := by
  rw [sequence,(path_effect ..).thenDo,install,RegExpSplitSite.write]
  cases RegExpMatch.resolve h (onHolder i j false).path with
  | false => rfl
  | true =>
    rw [ite_eq_left rfl,ite_eq_left rfl]
    dsimp only [effect,Option.bind_eq_bind,Option.bind_some]
    rw [place,sequence,RegExpMatch.SpeciesFlow.closure_effect]
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    rw [sequence,assign_effect]
    dsimp only [onHolder]
    cases RegExpMatchReject.put (RegExpMatch.closure h).2 j StringMatchIterator.species
      (.object (RegExpMatch.closure h).1) <;> rfl

theorem install_effect (i h) : effect ((ownOwner i).bind place) h =
    (do
      let o ← h.node i
      let some (.data (.object j) _ _ _) := o.own ctorKey | none
      install i j h) := by
  rw [sequence,ownOwner,effect]
  cases h.node i with
  | none => rfl
  | some o =>
    dsimp only [fetch,Option.bind_eq_bind,Option.bind_some]
    rcases o.own ctorKey with _|⟨(_|j|_),_,_,_⟩|_ <;> try rfl
    exact (sequence _ place h).symm.trans (place_effect i j h)

theorem entry_effect (x n a) :
    effect (entry ownOwner x n a) x.heap = setup x n a := by
  rw [entry,effect,setup]
  apply Reads.visit
  intro f
  apply Reads.visit
  intro v
  cases v with
  | object i =>
    dsimp only
    rw [sequence,install_effect]
    cases x.heap.node i with
    | none => rfl
    | some o =>
      dsimp only [Option.bind_eq_bind,Option.bind_some]
      rcases o.own ctorKey with _|⟨(_|j|_),_,_,_⟩|_ <;> rfl
  | _ => rfl

end JsProof.Test262.RegExpSplitDynamic.SplitFlow
