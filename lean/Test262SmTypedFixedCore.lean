import ObjectTypedIntegrity
import ObjectTypedOwnKeys
import Test262TypedArrayWriteDefine

/-!
Fixed and detached TypedArray SetIntegrityLevel and TestIntegrityLevel. Reuse the general traversal with integer-indexed own property lookup and the actual typed definition check. Observe the first index without expanding the remaining key interval.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmTypedFixed
open Objects
open Objects.Integrity (Ops Level Mutation Task close ordinary)
open Objects.Properties (Fields)
open TypedArrays (Witness Capacity)
open TypedArrays.Extensibility (Backing)
open TypedArrayIndex (Snapshot Valid Classified)
open TypedArrayWrite (fromHeap fromView defineIndexed)
open Assign (indexKey)
open Values (Number Text)



variable {S : Type}

def keys (a : Snapshot) (h : Heap S) (i : ObjectId) : Option (Outcome S (List Key)) := do
  let o ← h.node i
  pure (.normal (TypedArrays.Keys.plan a.record o).expand,h)

def own (a : Snapshot) (h : Heap S) (k : Key) : Option (Outcome S (Option Descriptor)) := do
  let d ← TypedArrayIndex.inspect a h k
  pure (.normal d,h)

-- Both integrity operations omit [[Value]]. If re-used with a value
-- patch, stop before any potentially effectful conversion.
def define (a : Snapshot) (h : Heap S) (k : Key) (d : Fields) : Option (Outcome S Bool) := do
  match ← TypedArrayIndex.route k with
  | .ordinary => ordinary.define h a.record.id k d
  | .numeric _ =>
    guard d.value.isNone
    let (result,state) ← defineIndexed (fun _ _ => none) (fromView a) (fromHeap a h) k d
    pure (result,state.heap)

def ops (a : Snapshot) (backing : Backing) : Ops S :=
  { ordinary with
    prevent := fun h i => if i == a.record.id then
      TypedArrays.Extensibility.prevent a.record backing h else ordinary.prevent h i
    keys := fun h i => if i == a.record.id then keys a h i else ordinary.keys h i
    own := fun h i k => if i == a.record.id then own a h k else ordinary.own h i k
    define := fun h i k d => if i == a.record.id then define a h k d else ordinary.define h i k d }

variable {h : Heap S} {a : Snapshot} {backing : Backing} {o : Objects.Object}

def Fixed (a : Snapshot) (b : Backing) :=
  TypedArrays.Extensibility.fixedLength a.record.view b = true

theorem closed (node : h.node a.record.id = some o) (fixed : Fixed a backing) :
    let t := h.setNode a.record.id (close o)
    (ops a backing).prevent h a.record.id = some (.normal true,t) ∧
    (ops a backing).extensible t a.record.id = some (.normal false,t) := by
  unfold ops
  dsimp only
  rw [ite_eq_left (show (a.record.id == a.record.id) = true from Nat.beq_refl _)]
  exact TypedArrays.Extensibility.succeeded node fixed

theorem enumerated (node : h.node a.record.id = some o) (b : Backing) :
    (ops a b).keys h a.record.id =
      some (.normal (TypedArrays.Keys.plan a.record o).expand,h) := by
  dsimp only [ops]
  rw [ite_eq_left (show (a.record.id == a.record.id) = true from Nat.beq_refl _)]
  change keys a h _ = _
  rw [keys,node]
  rfl

theorem first {n} (size : a.record.length = some (n+1)) :
    Valid a.record .posZero 0 :=
  ⟨rfl,by decide,n+1,size,Nat.zero_lt_succ n⟩

theorem numeric : Classified (indexKey 0) (.numeric .posZero) :=
  TypedArrayIndex.classified_iff.mp (by decide +kernel)

theorem descriptor (valid : Valid a.record .posZero 0) (h : Heap S) (b : Backing) :
    (ops a b).own h a.record.id (indexKey 0) =
      some (.normal (some (.fresh (a.value 0))),h) := by
  have seen : TypedArrayIndex.inspect a h (indexKey 0) = some (some (.fresh (a.value 0))) :=
    TypedArrayIndex.own_iff.mpr (by
      rw [← (TypedArrayIndex.descriptor_iff.mpr ⟨0,valid,rfl⟩ :
        a.descriptor .posZero = some (.fresh (a.value 0)))]
      exact .numeric numeric)
  dsimp only [ops]
  rw [ite_eq_left (show (a.record.id == a.record.id) = true from Nat.beq_refl _)]
  change own a h _ = _
  rw [own,seen]
  rfl

theorem refused {d : Fields} (valid : Valid a.record .posZero 0) (h : Heap S) (b : Backing)
    (empty : d.value.isNone = true) (no : TypedArrayWrite.permits d = false) :
    (ops a b).define h a.record.id (indexKey 0) d = some (.normal false,h) := by
  have blocked : defineIndexed (fun _ _ => none) (fromView a) (fromHeap a h) (indexKey 0) d =
      some (.normal false,fromHeap a h) :=
    TypedArrayWrite.define_iff.mpr ⟨_,numeric,.denied valid no⟩
  dsimp only [ops]
  rw [ite_eq_left (show (a.record.id == a.record.id) = true from Nat.beq_refl _)]
  change define a h _ _ = _
  rw [define,TypedArrayIndex.classified_iff.mpr numeric,blocked,empty]
  rfl

end JsProof.Test262.SmTypedFixed
