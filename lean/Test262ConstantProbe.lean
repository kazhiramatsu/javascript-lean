import Test262ConstantSites

/-! The property helper in a fresh Script realm. Non-writable and
non-configurable own data leave the heap unchanged. For ordinary mutable
global bindings the existing configurable probe exhibits the deletion. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Constants
open Objects Properties

variable {S : Type} {h : Heap S} {i : ObjectId} {o : Object}
  {key : Key} {old trial : Objects.Value}

theorem hidden_frozen (node : h.node i = some o)
    (own : o.own key = some (.data old false false false)) : ¬ Enumerates h i key := by
  intro path
  cases path with
  | own found hit visible =>
    cases Option.some.inj (node.symm.trans found)
    rw [own] at hit
    cases hit
    cases visible
  | parent found absent =>
    cases Option.some.inj (node.symm.trans found)
    rw [own] at absent
    cases absent

def FrozenProbe (call : Calls S) (h : Heap S) (i : ObjectId) (key : Key)
    (old trial : Objects.Value) : Prop :=
  Get call h i key (.object i) 1 (.normal old,h) ∧ ¬ Enumerates h i key ∧
    Objects.Set call h i key trial (.object i) 1 (.normal false,h) ∧
    WriteProbe call h i key old trial false h ∧
    delete h i key = some (.normal false,h) ∧
    ∃ o, h.node i = some o ∧ o.own key = some (.data old false false false)

theorem frozen_probe (call : Calls S) (node : h.node i = some o)
    (own : o.own key = some (.data old false false false)) (different : old ≠ trial) :
    FrozenProbe call h i key old trial := by
  have get : Get call h i key (.object i) 1 (.normal old,h) := ⟨_,.own node own,.data⟩
  have set : Objects.Set call h i key trial (.object i) 1 (.normal false,h) :=
    ⟨_,.own node own,.readonly⟩
  have no : same old trial = false :=
    Bool.eq_false_iff.mpr (fun eq => different ((same_iff _ _).mp eq))
  refine ⟨get,hidden_frozen node own,set,⟨h,old,set,get,no,.inr ⟨rfl,rfl⟩⟩,?_,o,node,own⟩
  rw [delete,node]
  simp only [own]
  rfl

def Site.probe (p : Site) (ids : Addresses) (call : Calls S) (h : Heap S) (k : Key) : Prop :=
  if p.mutable then
    ∃ after, Probed call h (ids p.holder) k (p.slot.value ids) p.slot.trial true after
  else FrozenProbe call h (ids p.holder) k (p.slot.value ids) p.slot.trial

def Executes (s : Constants.Statement) (p : Site) : Prop :=
  ∀ (S : Type) (call : Calls S) (h : Heap S) (ids : Addresses) (o : Object),
    h.node (ids p.holder) = some o → o.own s.base.key = some (p.descriptor ids) →
    p.probe ids call h s.base.key

theorem executes (s : Constants.Statement) (p : Site) : Executes s p := by
  intro _ call h ids o node own
  rw [Site.descriptor] at own
  rw [Site.probe]
  cases attr : p.mutable with
  | true =>
    rw [attr] at own
    exact probed call node own (p.slot.different ids)
  | false =>
    rw [attr] at own
    exact frozen_probe call node own (p.slot.different ids)

-- The two-node representative uses the holder itself for a self-reference.
-- The proof of the probe above also applies when other properties are present.
def Site.address (p : Site) (name : Identity) : ObjectId :=
  if name = p.holder then 0 else 1

def representative (s : Constants.Statement) (p : Site) : Heap Unit :=
  ⟨[{properties := [(s.base.key,p.descriptor p.address)]},{}],()⟩

theorem Executes.realized {s : Constants.Statement} {p : Site} (run : Executes s p)
    (call : Calls Unit) :
    p.probe p.address call (representative s p) s.base.key := by
  refine run Unit call _ p.address {properties := [(s.base.key,p.descriptor p.address)]} ?_ ?_
  · rw [Site.address,ite_eq_left rfl]
    rfl
  · exact Object.own_put ({} : Object) s.base.key (p.descriptor p.address)

end JsProof.Test262.Constants
