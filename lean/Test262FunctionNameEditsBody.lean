import Test262FunctionNameEditsWrite

/-! The local binding holds the original name and not a later read. Both writes happen on the same argument object. Deletion makes the inherited name visible. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionNameEdits
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open FunctionStorage (parent infoName)

open FunctionSurface (call read own erase)
open Test262.Properties (same same_iff)

def run (h : Helper) (strict : Bool) (s : Store) (i : ObjectId) : Option Store := do
  let old ← read s i infoName
  let _ ← attempt strict s i h.first
  let _ ← reads s i (h.seen.val old)
  let (b,m) ← erase s i infoName
  guard (same (flag b) (flag h.deleted))
  let _ ← reads m i (h.inherited.val old)
  guard (read m i (key "hasOwnProperty") == some (.object 2))
  let ownName ← own m i infoName
  guard (same (flag ownName) (flag h.own))
  let _ ← attempt strict m i h.second
  let _ ← reads m i (h.readback.val old)
  install m i h.replacement (h.result.val old)

def Ran (h : Helper) (strict : Bool) (s : Store) (i : ObjectId) (t : Store) : Prop :=
  ∃ old m obj, Reads s i old ∧
    Attempt strict s i h.first ∧ Reads s i (h.seen.val old) ∧
    Deletion.Removed s i infoName (.normal h.deleted,m) ∧ Reads m i (h.inherited.val old) ∧
    Get call m i (key "hasOwnProperty") (.object i) 4 (.normal (.object 2),m) ∧
    m.node i = some obj ∧ (obj.own infoName).isSome = h.own ∧
    Attempt strict m i h.second ∧ Reads m i (h.readback.val old) ∧
    Installed m i h.replacement (h.result.val old) t

theorem flag_eq {x y} (ok : same (flag x) (flag y) = true) : x = y :=
  Datum.flag.inj (Objects.Value.primitive.inj ((same_iff _ _).mp ok))

theorem ran {h strict s i t} (ok : run h strict s i = some t) : Ran h strict s i t := by
  obtain ⟨old,captured,r⟩ := Assign.bind_some_iff.mp ok
  obtain ⟨_,first,r⟩ := Assign.bind_some_iff.mp r
  obtain ⟨_,a,r⟩ := Assign.bind_some_iff.mp r
  obtain ⟨⟨bit,m⟩,del,r⟩ := Assign.bind_some_iff.mp r
  obtain ⟨_,d,r⟩ := Assign.bind_some_iff.mp r
  obtain ⟨_,b,r⟩ := Assign.bind_some_iff.mp r
  obtain ⟨_,method,r⟩ := Assign.bind_some_iff.mp r
  obtain ⟨own,got,r⟩ := Assign.bind_some_iff.mp r
  obtain ⟨_,checked,r⟩ := Assign.bind_some_iff.mp r
  obtain ⟨_,second,r⟩ := Assign.bind_some_iff.mp r
  obtain ⟨_,c,r⟩ := Assign.bind_some_iff.mp r
  obtain ⟨obj,node,direct⟩ := FunctionSurface.own_at got
  rw [flag_eq (guarded d)] at del
  exact ⟨old,m,obj,FunctionSurface.read_get captured,attempted first,seen a,
    FunctionSurface.erased del,seen b,FunctionSurface.read_get (eq_of_beq (guarded method)),node,
    direct.trans (flag_eq (guarded checked)),attempted second,seen c,installed r⟩

end JsProof.Test262.FunctionNameEdits
