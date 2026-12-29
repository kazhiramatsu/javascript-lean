import Test262DescriptorRules
import Test262ArraySizeRealm
import ObjectArrayBlockedLength
import ObjectCollectDescriptors

/-!
Array literals and a non-configurable element. In this fresh realm
Array.prototype is an empty array. Its get and write of 0 precede
the two definitions. The object ids of later literals are reserved
before use. No expression or getter exports any such identity.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 600000
namespace JsProof.Test262.ArrayLengthRestore
open Objects Values
open Objects.Arrays
open Objects.Properties (Fields Field)
open Assign (indexKey lengthKey)

abbrev Memory := Heap Unit

def ops : SetLength.Methods Unit := ArraySize.methods 6

def locked : Fields := {configurable := some false}

def attrs := ({} : Object).put Field.configurable.key (.fresh (.primitive (.flag false)))
def bag := ({} : Object).put lengthKey (.fresh (.object 3))

def world (o : Object) (n : Nat) : Memory :=
  ⟨[Arrays.build none 0 [],o,attrs,({} : Object).put Field.value.key (.fresh (Barrier.value n)),
    bag,{},{}],()⟩

theorem initialized (o : Object) (n : Nat) (strict : Bool) :
    let h := world o n
    Get ArraySize.inert h 0 lengthKey (.object 0) 3 (.normal (Barrier.value 0),h) ∧
    SetLength.Invoked ops 0 (.assign strict (Barrier.value 0)) h (.normal (Barrier.value 0),h) ∧
    Properties.toDescriptor ops.descriptor h h.nodes.length (.object 2) = some (.normal locked,h) := by
  refine ⟨Objects.get_iff.mpr rfl, SetLength.invoked_iff.mp ?_,rfl⟩
  cases strict <;> rfl

def items (ns : List Nat) : Arrays.Slots := ns.map fun i => some (Barrier.value i)

def prepare (ns : List Nat) (slot : Nat) : Option Object := do
  let o ← Arrays.literal (some 0) (items ns)
  guard (decide (slot < (items ns).length))
  Arrays.element o (items ns).length true (indexKey slot) locked

def Prepared (ns : List Nat) (slot n : Nat) (next : Object) : Prop :=
  ∃ o, Arrays.literal (some 0) (items ns) = some o ∧
    Arrays.lengthOf o = some ((items ns).length,true) ∧
    slot < (items ns).length ∧
    (∀ strict, let h := world o n
      Get ArraySize.inert h 0 lengthKey (.object 0) 3 (.normal (Barrier.value 0),h) ∧
      SetLength.Invoked ops 0 (.assign strict (Barrier.value 0)) h (.normal (Barrier.value 0),h) ∧
      Properties.toDescriptor ops.descriptor h h.nodes.length (.object 2) = some (.normal locked,h)) ∧
    Arrays.Element o (items ns).length true (indexKey slot) locked next ∧
    (world o n).setNode 1 next = world next n

theorem prepared {ns : List Nat} {slot next} (n : Nat) (ok : prepare ns slot = some next) :
    Prepared ns slot n next := by
  obtain ⟨o,lit,rest⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨guarded,step⟩ := DescriptorScripts.guard_then.mp rest
  exact ⟨o,lit,(Arrays.literal_length lit).1,of_decide_eq_true guarded,initialized o n,
    Arrays.element_iff.mp step,rfl⟩

theorem applied {h z : Memory} {i n} (ev : Barrier.Evidence h i n z) :
    SetLength.Applied ops.numbers ops.rangeProto i (Barrier.rhs n) h (.normal false,z) := by
  cases ev.sets ops with
  | rejected hit locked =>
    obtain ⟨o,_,_,node,size,_⟩ := ev.partialWrite
    rw [hit] at node
    cases node
    obtain ⟨_,_,own⟩ := Barrier.writable size
    rw [own] at locked
    cases locked
  | write _ _ actual => exact actual

def Rejected (many : Bool) (o : Object) (n : Nat) (z : Memory) : Prop :=
  let h := world o n
  if many then
    h.node 4 = some bag ∧
    Properties.Collects ops.descriptor h.nodes.length 4 h bag.ownKeys
      (.normal [(lengthKey,Barrier.rhs n)],h) ∧
    SetLength.Applied ops.numbers ops.rangeProto 1 (Barrier.rhs n) h (.normal false,z) ∧
    SetLength.Request.report 1 (.define .object (.object 3)) (.normal false,z) = (.typeError,z)
  else SetLength.Invoked ops 1 (.define .object (.object 3)) h (.typeError,z)

theorem rejected {o : Object} {n z} (many : Bool) (ev : Barrier.Evidence (world o n) 1 n z) :
    Rejected many o n z := by
  cases many with
  | false =>
    exact ⟨(.normal false,z),Outcome.Follows.normal (a:=Barrier.rhs n)
      (t:=world o n) rfl (applied ev),rfl⟩
  | true => exact ⟨rfl,Properties.collect_iff.mp rfl,applied ev,rfl⟩

end JsProof.Test262.ArrayLengthRestore
