import FlowIntrinsicVerifyFrozen
import Test262ModuleSourceRealmProof

/-!
Both branches of the property helper retain the resulting heap. The
tag accessor's deletion and redefinition operate on the same prototype
node and preserve the caller's two subsequent receiver checks.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.SourceSlots
open Test262 Test262.ModuleSourceRealm Objects
open GeneratorMeta (Store V num)
open PropertyComposition (Invocation Code)
open Flow (Runs System)

variable {S : Type} {sys : System (Heap S) Invocation Unit}
  {h t : Heap S} {id : ObjectId} {slot : DataProbe.Slot} {calls : Calls S}

def probe (calls : Calls S) (id : ObjectId) (slot : DataProbe.Slot) : Code S :=
  if slot.configurable then
    PropertyComposition.probe calls id slot.key slot.initial DataProbe.trial slot.writable
  else IntrinsicProbe.frozen calls id slot.key slot.initial DataProbe.trial

theorem probe_iff :
    Runs sys (probe calls id slot) h () t ↔ DataProbe.Outcome slot calls h id t := by
  rw [probe,DataProbe.Outcome]
  split
  · exact PropertyComposition.probe_iff
  · exact IntrinsicProbe.frozen_iff

def Checked (sys : System (Heap S) Invocation Unit) (calls : Calls S)
    (h : Heap S) (id : ObjectId) (slot : DataProbe.Slot) : Prop :=
  ∃ t, Runs sys (probe calls id slot) h () t ∧ DataProbe.After slot h id t ∧
    ∀ u, Runs sys (probe calls id slot) h () u → u = t

theorem checked_iff : Checked sys calls h id slot ↔
    ∃ t, DataProbe.Outcome slot calls h id t ∧ DataProbe.After slot h id t ∧
      ∀ u, DataProbe.Outcome slot calls h id u → u = t := by
  constructor
  · rintro ⟨t,run,after,unique⟩
    exact ⟨t,probe_iff.mp run,after,fun u h => unique u (probe_iff.mpr h)⟩
  · rintro ⟨t,run,after,unique⟩
    exact ⟨t,probe_iff.mpr run,after,fun u h => unique u (probe_iff.mp h)⟩

abbrev Machine := System Store Invocation Unit
variable {m : Machine}

def read (id : ObjectId) (key : Key) : Flow.Plan Store Invocation Unit (Objects.Completion V) :=
  .action (fun h => get call h id key (.object id) 1) "intrinsic lookup failed"

theorem read_iff {i : ObjectId} {key : Key} {s t : Store} {v : Objects.Completion V} :
    Runs m (read i key) s v t ↔ Get call s i key (.object i) 1 (v,t) :=
  Runs.action_iff.trans get_iff.symm

def dropTag : Flow.Plan Store Invocation Unit (Objects.Completion Bool) :=
  .action (fun h => Test262.Properties.delete h abstractProto tagKey) "tag deletion failed"

def restore : Flow.Plan Store Invocation Unit Object :=
  .action (fun h => do
    let obj ← h.node abstractProto
    let restored ← Objects.Properties.define obj tagKey tagFields
    return (restored,h.setNode abstractProto restored)) "tag restoration failed"

theorem restore_iff :
    Runs m restore erased proto realm ↔
      Objects.Properties.Applied (proto.erase tagKey) tagKey tagFields proto ∧
        erased.setNode abstractProto proto = realm := by
  rw [restore,Runs.action_iff,← Objects.Properties.define_iff]
  have here : erased.node abstractProto = some (proto.erase tagKey) := rfl
  rw [here]
  simp only [Option.bind_eq_bind,Option.bind_some]
  cases Objects.Properties.define (proto.erase tagKey) tagKey tagFields with
  | none =>
    constructor
    · intro eq; cases eq
    · rintro ⟨bad,_⟩; cases bad
  | some obj =>
    constructor
    · intro eq; cases eq; exact ⟨rfl,rfl⟩
    · rintro ⟨eq,same⟩; cases eq; exact congrArg (fun h => some (proto,h)) same

def invoke (receiver : V) : Flow.Plan Store Invocation Unit (Objects.Completion V) :=
  .action (fun h => some (call tagGetter receiver [] h)) "tag getter"

def Tag (m : Machine) : Prop :=
  proto.own tagKey = some tagDescriptor ∧
  ¬ Test262.Properties.Enumerates realm abstractProto tagKey ∧
  Runs m (read abstractProto tagKey) realm (.normal .undef) realm ∧
  Runs m dropTag realm (.normal true) erased ∧
  (proto.erase tagKey).own tagKey = none ∧ Runs m restore erased proto realm ∧
  callable tagGetter = true ∧
  Runs m (invoke (num 262)) realm (.normal .undef) realm ∧
  Runs m (invoke (.object abstractProto)) realm (.normal .undef) realm

theorem tag_iff : Tag m ↔ TagProbed := by
  constructor
  · rintro ⟨own,hidden,receiver,deleted,absent,restore,callable,primitive,unbranded⟩
    obtain ⟨applied,same⟩ := restore_iff.mp restore
    exact ⟨own,hidden,read_iff.mp receiver,Runs.action_iff.mp deleted,absent,applied,same,
      callable,Option.some.inj (Runs.action_iff.mp primitive),Option.some.inj (Runs.action_iff.mp unbranded)⟩
  · intro h
    exact ⟨h.own,h.hidden,read_iff.mpr h.receiver,Runs.action_iff.mpr h.deleted,h.absent,
      restore_iff.mpr ⟨h.restored,h.sameHeap⟩,h.getter,
      Runs.action_iff.mpr (congrArg some h.primitive),Runs.action_iff.mpr (congrArg some h.unbranded)⟩

end JsProof.JSCert.Registered.SourceSlots
