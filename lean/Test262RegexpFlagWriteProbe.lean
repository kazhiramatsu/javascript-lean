import Test262RegexpTerm

/-! propertyHelper.js with the same nonempty key passed twice. Its
isWritable checks SameValue after the attempted write. If the supplied
value is the old value the helper reports success despite a false
[[Set]] result and attempts to delete the absent own property. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.RegexpFlagWrite
open Objects
open Values (Datum Text)
open RegExpFlags (Flag)
open StringFlags (prototype getter reading create)
open RegexpFlagAccess (Standard)

def Reads (r : StringFlags.Realm) (i : ObjectId) (f : Flag) (old : Datum) :=
  Get (getter r.scope) r.heap i f.key (.object i) 3 (.normal (.primitive old),r.heap)

structure Probe (r : StringFlags.Realm) (i : ObjectId) (f : Flag)
    (old trial : Datum) (reported : Bool) : Prop where
  missing : ∃ o, r.heap.node i = some o ∧ o.own f.key = none
  saved : Reads r i f old
  attempt : Objects.Set (getter r.scope) r.heap i f.key (.primitive trial) (.object i) 3
    (.normal false,r.heap)
  strict : strictSet (getter r.scope) r.heap i f.key (.primitive trial) (.object i) 3 =
    some (.typeError,r.heap)
  readback : Reads r i f old
  compared : Harness.same old trial = reported
  restore : reported = true → Properties.delete r.heap i f.key = some (.normal true,r.heap)
  final : Reads r i f old

theorem cannot_write {h : Heap S}
    (path : Search h i k n (some ⟨b,.accessor g none e c⟩)) (call : Calls S) (v : Objects.Value) :
    Objects.Set call h i k v (.object i) n (.normal false,h) ∧
    strictSet call h i k v (.object i) n = some (.typeError,h) := by
  have blocked : Objects.Set call h i k v (.object i) n (.normal false,h) :=
    ⟨_,path,.missing⟩
  refine ⟨blocked,?_⟩
  rw [strictSet,set_iff.mp blocked]
  rfl

theorem delete_missing {h : Heap S} (node : h.node i = some o) (absent : o.own k = none) :
    Properties.delete h i k = some (.normal true,h) := by
  simp only [Properties.delete,node,absent]

theorem probe (ok : Standard r) (codes : Text) (f : Flag) (trial : Datum) :
    let (i,t) := create r codes
    let old := Datum.flag (codes.contains f.unit)
    Probe t i f old trial (Harness.same old trial) := by
  have path := RegexpFlagAccess.lookup ok codes f
  have allocated := StringFlags.fresh r codes
  have read := StringFlags.flag allocated.2.2.1 f path
  have blocked := cannot_write path (getter (create r codes).2.scope) (.primitive trial)
  refine ⟨⟨_,allocated.2.1,RegexpFlagAccess.absent f⟩,read,blocked.1,blocked.2,
    read,rfl,?_,read⟩
  intro _
  exact delete_missing allocated.2.1 (RegexpFlagAccess.absent f)

theorem old_value {r : StringFlags.Realm} {f : Flag} {a d : Datum} {b : Bool}
    (ran : Probe r i f a d b) : b = true ↔ a = d := by
  rw [← ran.compared,Harness.same_iff]

end JsProof.Test262.RegexpFlagWrite
