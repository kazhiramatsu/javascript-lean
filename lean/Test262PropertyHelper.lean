import ObjectRules
import Test262Assert

/-! Ordinary own data properties tested by harness/propertyHelper.js.
The helper reads the old value and probes writability by assignment and a
SameValue readback. A successful write is reverted. For configurable
properties the final delete remains effective without a restore option. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Properties
open JsProof.Objects

variable {S : Type}

def same : Objects.Value → Objects.Value → Bool
  | .primitive a, .primitive b => Harness.same a b
  | .object a, .object b | .symbol a, .symbol b => decide (a = b)
  | _, _ => false

theorem same_iff (x y : Objects.Value) : same x y = true ↔ x = y := by
  cases x <;> cases y <;> simp only [same,Harness.same_iff,decide_eq_true_eq,
    Objects.Value.primitive.injEq,Objects.Value.object.injEq,Objects.Value.symbol.injEq]
  all_goals exact ⟨fun eq => (by cases eq),fun eq => (by cases eq)⟩

-- Membership of one string name in ordinary for-in traversal. A present
-- non-enumerable own property also shadows all inherited properties.
inductive Enumerates (h : Heap S) : ObjectId → Key → Prop where
  | own : h.node i = some o → o.own (.string s) = some d → d.enumerable = true →
      Enumerates h i (.string s)
  | parent : h.node i = some o → o.own k = none → o.prototype = some j →
      Enumerates h j k → Enumerates h i k

variable {h : Heap S} {i : ObjectId} {k : Key} {old trial : Objects.Value}
  {w : Bool} {o : Object}

theorem hidden (node : h.node i = some o) (own : o.own k = some (.data old w false true)) :
    ¬ Enumerates h i k := by
  intro path
  cases path with
  | own found hit visible =>
    cases Option.some.inj (node.symm.trans found)
    rw [own] at hit
    cases hit
    cases visible
  | parent found missing =>
    cases Option.some.inj (node.symm.trans found)
    rw [own] at missing
    cases missing

-- OrdinaryDelete on a resolved key. The test realm is an ordinary holder
-- or function object. No integer-indexed exotic deletion is admitted.
def delete (h : Heap S) (i : ObjectId) (k : Key) : Option (Outcome S Bool) :=
  match h.node i with
  | none => none
  | some o =>
    match o.own k with
    | none => some (.normal true,h)
    | some d => if d.configurable then some (.normal true,h.setNode i (o.erase k))
                else some (.normal false,h)

theorem delete_present {d : Descriptor} (node : h.node i = some o)
    (own : o.own k = some d) (config : d.configurable = true) :
    delete h i k = some (.normal true,h.setNode i (o.erase k)) ∧
    (h.setNode i (o.erase k)).node i = some (o.erase k) ∧ (o.erase k).own k = none := by
  refine ⟨?_,Heap.node_setNode node _,o.own_erase k⟩
  simp only [delete,node,own,config,ite_true]

-- isWritable uses a sloppy-mode assignment on the helper's own code path.
-- The observed result comes from its readback rather than the return value
-- of [[Set]]. The original value is written back only on success.
def WriteProbe (call : Calls S) (h : Heap S) (i : ObjectId) (k : Key)
    (old trial : Objects.Value) (w : Bool) (ready : Heap S) : Prop :=
  ∃ changed observed,
    Objects.Set call h i k trial (.object i) 1 (.normal w,changed) ∧
    Get call changed i k (.object i) 1 (.normal observed,changed) ∧
    same observed trial = w ∧
    ((w = true ∧ Objects.Set call changed i k old (.object i) 1 (.normal true,ready)) ∨
      (w = false ∧ ready = changed))

theorem write_probe (call : Calls S) (node : h.node i = some o)
    (own : o.own k = some (.data old w false true)) (different : old ≠ trial) :
    ∃ ready restored, WriteProbe call h i k old trial w ready ∧
      ready.node i = some restored ∧ restored.own k = some (.data old w false true) := by
  cases w with
  | false =>
    have no : same old trial = false :=
      Bool.eq_false_iff.mpr (fun eq => different ((same_iff _ _).mp eq))
    exact ⟨h,o,⟨h,old,⟨_,.own node own,.readonly⟩,⟨_,.own node own,.data⟩,
      no,.inr ⟨rfl,rfl⟩⟩,node,own⟩
  | true =>
    let entry := Descriptor.data trial true false true
    let changed := h.setNode i (o.put k entry)
    have next : changed.node i = some (o.put k entry) := Heap.node_setNode node _
    have hit := o.own_put k entry
    exact ⟨_,_,⟨changed,trial,⟨_,.own node own,.data (.replace node own)⟩,
      ⟨_,.own next hit,.data⟩,(same_iff _ _).mpr rfl,
      .inl ⟨rfl,⟨_,.own next hit,.data (.replace next hit)⟩⟩⟩,
      Heap.node_setNode next _,Object.own_put _ _ _⟩

-- Complete successful probe for non-enumerable configurable data entries.
-- The checks on the supplied descriptor literal are separate in the
-- statement semantics. The post-state exhibits the actual deletion.
def Probed (call : Calls S) (h : Heap S) (i : ObjectId) (k : Key)
    (old trial : Objects.Value) (w : Bool) (after : Heap S) : Prop :=
  ∃ original ready restored final,
    h.node i = some original ∧ original.own k = some (.data old w false true) ∧
    Get call h i k (.object i) 1 (.normal old,h) ∧ ¬ Enumerates h i k ∧
    WriteProbe call h i k old trial w ready ∧
    ready.node i = some restored ∧ restored.own k = some (.data old w false true) ∧
    delete ready i k = some (.normal true,after) ∧ after.node i = some final ∧ final.own k = none

theorem probed (call : Calls S) (node : h.node i = some o)
    (own : o.own k = some (.data old w false true)) (different : old ≠ trial) :
    ∃ after, Probed call h i k old trial w after := by
  obtain ⟨ready,restored,checked,found,again⟩ := write_probe call node own different
  obtain ⟨done,last,missing⟩ := delete_present found again rfl
  exact ⟨_,o,ready,restored,_,node,own,⟨_,.own node own,.data⟩,hidden node own,checked,
    found,again,done,last,missing⟩

end JsProof.Test262.Properties
