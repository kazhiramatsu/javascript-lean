import JModelIteratorMetaTrial
import JModelIteratorPropertyAccess
import FlowIntrinsicSnapshot
import Test262IteratorMembers

/-!
A heap component threads property effects through the generator metadata world. A descriptor allocation extends the role table, while ordinary reads and writes preserve the rest of the world.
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

def heap : Cell World GeneratorMeta.Store where
  get := World.heap
  put w h := {w with heap := h}
  readBack _ _ := rfl
  untouched _ := rfl
  overwrite _ _ _ := rfl

def fire := KeyedConstruction.dispatch (IteratorProperty.hooks invoke)

def fetchValue (i : ObjectId) (k : Key) : Code World (Objects.Completion V) :=
  heap.embed (Flow.OrdinaryAccess.get fire i k (.object i) 1)

def demand (i : ObjectId) (k : Key) (v : V) : Code World Unit :=
  (fetchValue i k).bind fun r => insist (decide (r = .normal v)) (.done ())

theorem fetched {h : World} {t : GeneratorMeta.Store} {i : ObjectId} {k : Key}
    {r : Objects.Completion V} (ok : Get invoke h.heap i k (.object i) 1 (r,t)) :
    Ends (fetchValue i k) h r {h with heap := t} := by
  apply (frame heap).mpr
  exact ⟨t,relation.mpr ((Flow.OrdinaryAccess.get_iff
    (KeyedConstruction.dispatches (IteratorProperty.hooks invoke)) ..).mpr (get_iff.mp ok)),rfl⟩

theorem demand_iff {h t : World} {i : ObjectId} {k : Key} {v x : V}
    (read : Reads h i k v) :
    Ends (demand i k x) h () t ↔ v = x ∧ t = h := by
  rw [demand,AsyncMachine.bind]
  constructor
  · rintro ⟨r,u,got,tail⟩
    obtain ⟨rfl,rfl⟩ := AsyncMachine.unique (fetched (h:=h) read) got
    obtain ⟨check,done⟩ := checked.mp tail
    cases relation.mp done
    exact ⟨Objects.Completion.normal.inj (of_decide_eq_true check),rfl⟩
  · rintro ⟨rfl,rfl⟩
    exact ⟨_,_,fetched (h:=t) read,checked.mpr ⟨decide_eq_true rfl,relation.mpr .done⟩⟩

def descriptor : Code World ObjectId :=
  (heap.embed (Flow.Linear.closed (IntrinsicPlans.snapshot arrayId 0 speciesKey))).bind fun i =>
    .read fun h => .write (h.mark i .plain) (.done i)

theorem descriptor_run {s : World} (ok : IteratorMembers.Materialized s) :
    Ends descriptor s (fromSpecies s).1 (fromSpecies s).2 := by
  rw [descriptor,AsyncMachine.bind]
  exact ⟨(fromSpecies s).1,{s with heap := (fromSpecies s).2.heap},
    (frame heap).mpr ⟨_,relation.mpr (Flow.Linear.closed_iff.mpr
      ((IntrinsicPlans.snapshot_iff (sys := IntrinsicPlans.system)).mpr ok.created)),rfl⟩,
    relation.mpr (.read (.write .done))⟩

def getter : Code World Unit :=
  (emit fun h => h.fresh .plain {prototype := some 0}).bind fun receiver =>
    descriptor.bind fun i =>
      (demand i (key "get") (.object getterId)).bind fun _ =>
        (heap.embed (fire getterId (.object receiver) [])).bind fun r =>
          insist (decide (r = .normal (.object receiver))) (.done ())

theorem getter_run {t : World} (ok : IteratorMembers.Called t) :
    Ends getter (world false .plain) () t := by
  rw [getter,AsyncMachine.bind]
  refine ⟨newThis.1,newThis.2,Flow.Linear.trace_iff.mpr rfl,AsyncMachine.bind.mpr
    ⟨_,_,descriptor_run ok.obtained,AsyncMachine.bind.mpr
      ⟨(),_,(demand_iff ok.obtained.getter).mpr ⟨rfl,rfl⟩,AsyncMachine.bind.mpr
        ⟨.normal (.object newThis.1),t,?_,checked.mpr ⟨decide_eq_true rfl,relation.mpr .done⟩⟩⟩⟩⟩
  refine (frame heap).mpr ⟨t.heap,Flow.Linear.trace_iff.mpr (congrArg some ok.called),?_⟩
  rw [ok.final]
  rfl

end JsProof.JSCert.Registered.IteratorMembersClient
