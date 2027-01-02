import JModelIteratorMemberAccess

/-!
The species helper first checks for the missing setter. It then performs an actual failed write, re-reads the constructor, checks enumerability and deletes the descriptor.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.JSCert.Registered.IteratorMembersClient
open Test262 Objects AsyncMachine
open GeneratorMeta (V key flag num Probe World)
open Flow.Linear (Code effect insist fetch)

open IteratorMembers (Site arrayId protoId speciesKey getterId speciesDesc invoke world
  fromSpecies newThis Reads)
open Flow.Linear (Cell emit)

open IteratorMembers (desc deleted)

def erase (i : ObjectId) (k : Key) (expected : Bool) : Code World Unit :=
  .read fun h => fetch (Test262.Properties.delete h.heap i k) fun r =>
    .write {h with heap := r.2} <| insist (decide (r.1 = .normal expected)) (.done ())

theorem erased {s : World} {t : GeneratorMeta.Store} {i : ObjectId} {k : Key} {b : Bool}
    (ok : Test262.Properties.delete s.heap i k = some (.normal b,t)) :
    Ends (erase i k b) s () {s with heap := t} := by
  rw [erase,relation,Flow.Runs.read_iff,ok,fetch,Flow.Runs.write_iff,← relation,checked]
  exact ⟨decide_eq_true rfl,relation.mpr .done⟩

def writeTrial (x : V) : Code World Unit :=
  (heap.embed (Flow.OrdinaryAccess.set fire arrayId speciesKey x (.object arrayId) 1)).bind fun r =>
    insist (decide (r = .normal false)) (.done ())

theorem writeTrial_run {s : World} {x : V} (ok : Set invoke s.heap arrayId speciesKey x
    (.object arrayId) 1 (.normal false,s.heap)) : Ends (writeTrial x) s () s := by
  rw [writeTrial,AsyncMachine.bind]
  refine ⟨.normal false,s,(frame heap).mpr ⟨s.heap,?_,rfl⟩,
    checked.mpr ⟨decide_eq_true rfl,relation.mpr .done⟩⟩
  exact relation.mpr ((Flow.OrdinaryAccess.set_iff
    (KeyedConstruction.dispatches (IteratorProperty.hooks invoke)) ..).mpr (set_iff.mp ok))

def trial : Code World Unit :=
  (demand arrayId speciesKey (.object arrayId)).bind fun _ =>
    fetch (GeneratorMeta.trialValue (.object arrayId)) fun x =>
      (writeTrial x).bind fun _ =>
        (demand arrayId speciesKey (.object arrayId)).bind fun _ =>
          insist (!Test262.Properties.same (.object arrayId) x) <| .read fun h =>
            fetch (h.heap.node arrayId) fun owner =>
              fetch (owner.own speciesKey) fun d =>
                insist (!d.enumerable) <|
                  (erase arrayId speciesKey true).bind fun _ => .read fun t =>
                    insist ((t.heap.node arrayId).bind (fun o => o.own speciesKey)).isNone (.done ())

theorem trial_run {t : World} (ok : IteratorMembers.Accessor t) : Ends trial desc () t := by
  rw [trial,AsyncMachine.bind]
  refine ⟨(),desc,(demand_iff ok.before).mpr ⟨rfl,rfl⟩,?_⟩
  rw [ok.trial,fetch,AsyncMachine.bind]
  refine ⟨(),desc,writeTrial_run (s:=desc) ok.rejected,AsyncMachine.bind.mpr
    ⟨(),desc,(demand_iff ok.after).mpr ⟨rfl,rfl⟩,?_⟩⟩
  rw [ok.unequal]
  refine checked.mpr ⟨rfl,relation.mpr (.read ?_)⟩
  change Flow.Runs _ (insist (!speciesDesc.enumerable) _) _ _ _
  rw [ok.hidden,← relation,checked]
  refine ⟨rfl,AsyncMachine.bind.mpr ⟨(),t,?_,relation.mpr (.read ?_)⟩⟩
  · have removed := erased (s:=desc) ok.removed
    rw [ok.final] at removed ⊢
    exact removed
  · rw [ok.absent]
    exact .done

def accessor : Code World Unit :=
  descriptor.bind fun i =>
    (demand i (key "set") .undef).bind fun _ =>
      (demand i (key "get") (.object getterId)).bind fun _ =>
        .read fun h => insist (h.role getterId).callable trial

theorem accessor_run {t : World} (ok : IteratorMembers.Accessor t) :
    Ends accessor IteratorMembers.start () t := by
  rw [accessor,AsyncMachine.bind]
  exact ⟨_,_,descriptor_run ok.descriptor,AsyncMachine.bind.mpr
    ⟨(),_,(demand_iff ok.descriptor.setter).mpr ⟨rfl,rfl⟩,AsyncMachine.bind.mpr
      ⟨(),desc,(demand_iff ok.descriptor.getter).mpr ⟨rfl,rfl⟩,
        relation.mpr (.read (relation.mp (checked.mpr ⟨ok.descriptor.callable,trial_run ok⟩)))⟩⟩⟩

end JsProof.JSCert.Registered.IteratorMembersClient
