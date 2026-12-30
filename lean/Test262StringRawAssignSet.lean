import ObjectArrayWrite
import Test262StringRaw

/-! Array exotic assignment to a data property named raw. Resolve
inherited descriptors first. A failed lookup, a non-writable data
property and any accessor are outside the successful update route.
The result agrees with both OrdinarySet and the array data branch,
and preserves the receiver's length and unrelated own properties. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 2600000

namespace JsProof.Test262.StringRawAssign
open Objects
open StringScripts (World)
open Objects.StringRaw (rawKey)

def allowed : Option Descriptor → Bool
  | none | some (.data _ true ..) => true
  | _ => false

variable {S : Type} {h t : Heap S} {i : ObjectId} {v : Objects.Value}

def write (h : Heap S) (i : ObjectId) (v : Objects.Value) : Option (Heap S) := do
  let hit ← search h i rawKey h.nodes.length
  if allowed (hit.map Found.descriptor) then
    let o ← h.node i
    let _ ← Arrays.lengthOf o
    let d ← o.replacement rawKey v
    return h.setNode i (o.put rawKey d)
  else none

theorem dispatch {d : Option Descriptor} (yes : allowed d = true)
    (data : WriteData h rawKey v (.object i) (.normal true,t)) (call : Calls S) :
    Write call h rawKey v (.object i) d (.normal true,t) := by
  cases d with
  | none => exact .absent data
  | some d =>
    cases d with
    | accessor => cases yes
    | data _ w _ _ =>
      cases w with
      | false => cases yes
      | true => exact .data data

def Written (h : Heap S) (i : ObjectId) (v : Objects.Value) (t : Heap S) : Prop :=
  (∀ call, Set call h i rawKey v (.object i) h.nodes.length (.normal true,t)) ∧
  ∃ o after n w, h.node i = some o ∧ t.node i = some after ∧
    Arrays.lengthOf o = some (n,w) ∧ Arrays.lengthOf after = some (n,w) ∧
    Arrays.writeElement o n w rawKey v = (true,after) ∧
    after.own rawKey = o.replacement rawKey v ∧
    (∀ k, k ≠ rawKey → after.own k = o.own k) ∧
    (∀ j, j ≠ i → t.node j = h.node j)

theorem non_index (n : Nat) : Arrays.eligible n rawKey = false := by
  rw [Arrays.eligible,show rawKey.arrayIndex = none from rfl]
  rfl

theorem written (ok : write h i v = some t) : Written h i v t := by
  obtain ⟨hit,found,tail⟩ := Assign.bind_some_iff.mp ok
  split at tail
  next yes =>
    obtain ⟨o,node,tail⟩ := Assign.bind_some_iff.mp tail
    obtain ⟨⟨n,w⟩,size,tail⟩ := Assign.bind_some_iff.mp tail
    obtain ⟨d,replaced,done⟩ := Assign.bind_some_iff.mp tail
    cases done
    have effect := Arrays.write_existing w (non_index n) replaced
    have kept := Arrays.write_length (by decide : rawKey ≠ Assign.lengthKey) size effect
    rw [non_index,ite_eq_right Bool.false_ne_true] at kept
    have store : WriteData h rawKey v (.object i) (.normal true,h.setNode i (o.put rawKey d)) :=
      writeData_iff.mpr (by simp only [writeData,node,replaced])
    exact ⟨fun call => ⟨hit,search_iff.mpr found,dispatch yes store call⟩,
      o,_,n,w,node,Heap.node_setNode node _,size,kept,effect,Arrays.write_readback effect,
      fun _ ne => o.own_put_other ne _,fun _ ne => h.node_setNode_other ne _⟩
  next => cases tail

end JsProof.Test262.StringRawAssign
