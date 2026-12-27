import Test262SuperCallsForward

/-!
One host-created realm supplies distinct intrinsic object and function
prototypes. Updating the dynamic function's public prototype property
does not change its realm. The reflected newTarget reaches super unchanged.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.SuperCalls
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State put)
open AssignmentProperty (Layout declare)
open CompoundAccess (plain constant)
open SuperErrors (Expected)
open JsProof.Test262.Runtime (Lexeme)

def otherObject := SuperErrors.initial.nodes.length
def otherFunction := otherObject + 1
def target := otherObject + 2

def foreignStart : World :=
  let (_,h) := SuperErrors.initial.allocate {}
  let (_,t) := h.allocate {(ObjectBox.functionObject 0) with prototype := some otherObject}
  let dynamic := {(ObjectBox.functionObject 0) with prototype := some otherFunction}
  let (_,u) := t.allocate (dynamic.put (key "prototype") (.data (.object (target+1)) true false false))
  (u.allocate {prototype := some otherObject, properties :=
    [(key "constructor",.data (.object target) true false true)]}).2

def changed := Objects.set plain.calls foreignStart target (key "prototype") (.primitive .null)
  (.object target) foreignStart.nodes.length

def foreignEntry : Option Entry := do
  let (.normal true,h) ← changed | none
  let e := derived h (.given []) .empty (some target)
  let w ← reflect e.heap []
  return {plan := {e.plan with origin := .foreign, fallback := otherObject}, heap := w}

def realmEntry := foreignEntry.getD twice
def result := realmEntry.plan.run realmEntry.heap
def receiver := realmEntry.heap.nodes.length

def expectedId : ProtoRealm.Origin → ObjectId
  | .current => ObjectBox.Brand.ordinary.prototype
  | .foreign => otherObject

theorem foreign_set :
    ∃ h, Objects.Set plain.calls foreignStart target (key "prototype") (.primitive .null)
      (.object target) foreignStart.nodes.length (.normal true,h) ∧
      ObjectBox.read h target (key "prototype") = some (.primitive .null) ∧
      foreignEntry = some realmEntry ∧
      ObjectBox.read realmEntry.heap target (key "prototype") = some (.primitive .null) :=
  ⟨(changed.getD (.typeError,foreignStart)).2,Objects.set_iff.mpr rfl,rfl,rfl,rfl⟩

theorem foreign_selected (call : Calls Unit) :
    let initial : ProtoRealm.Actor := ⟨.foreign,.object (target+1)⟩
    let actor := initial.update (.primitive .null)
    Objects.Set call initial.heap 0 (key "prototype") (.primitive .null) (.object 0) 1
      (.normal true,actor.heap) ∧
    ProtoRealm.Select call actor .object (.intrinsic .foreign .object) ∧
    realmEntry.plan.target = target ∧ realmEntry.plan.origin = actor.realm ∧
    ObjectBox.read realmEntry.heap target (key "prototype") = some actor.current ∧
    realmEntry.plan.proto realmEntry.heap target = some otherObject ∧
    otherObject ≠ ObjectBox.Brand.ordinary.prototype :=
  ⟨ProtoRealm.update_target _ _ _,(ProtoRealm.select_iff call).mp rfl,rfl,rfl,rfl,rfl,by decide⟩

theorem foreign_constructed :
    realmEntry.Constructed receiver result.2 ∧
    Lineage.objectGet ObjectBox.realm result.2 (.object receiver) =
      some (.normal (.object otherObject),result.2) :=
  ⟨constructed_iff.mp rfl,rfl⟩

def foreign (expected : ProtoRealm.Origin) : Option World := do
  let e ← foreignEntry
  let (created,w) ← e.run
  let (.normal observed,t) ← Lineage.objectGet ObjectBox.realm w (.object created) | none
  guard (decide (observed = .object (expectedId expected)))
  return t

def Foreign (expected : ProtoRealm.Origin) (t : World) :=
  ∃ e self w, foreignEntry = some e ∧ e.Constructed self w ∧
    Lineage.objectGet ObjectBox.realm w (.object self) =
      some (.normal (.object (expectedId expected)),t)

theorem foreign_iff {expected : ProtoRealm.Origin} {t : World} :
    foreign expected = some t ↔ Foreign expected t := by
  constructor
  · intro ok
    unfold foreign at ok
    obtain ⟨e,entry,ok⟩ := unpack ok
    obtain ⟨⟨self,w⟩,run,ok⟩ := unpack ok
    obtain ⟨⟨tag,_⟩,read,ok⟩ := unpack ok
    cases tag <;> try cases ok
    obtain ⟨_,seen,done⟩ := unpack ok
    cases done
    rw [of_decide_eq_true (guarded seen)] at read
    exact ⟨_,_,_,entry,constructed_iff.mp run,read⟩
  · rintro ⟨e,self,w,entry,run,read⟩
    refine repack entry (repack (constructed_iff.mpr run) (repack read ?_))
    dsimp only
    rw [decide_eq_true (Eq.refl (Objects.Value.object (expectedId expected)))];rfl

theorem foreign_only {expected : ProtoRealm.Origin} {t : World} (hit : Foreign expected t) :
    expected = .foreign := by
  obtain ⟨e,self,w,entry,run,read⟩ := hit
  obtain ⟨_,_,_,exactEntry,_⟩ := foreign_set
  cases Option.some.inj (entry.symm.trans exactEntry)
  cases Option.some.inj ((constructed_iff.mpr run).symm.trans
    (constructed_iff.mpr foreign_constructed.1))
  have eq := Option.some.inj (read.symm.trans foreign_constructed.2)
  cases expected
  · cases eq
  · rfl
end JsProof.Test262.SuperCalls
