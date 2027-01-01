import JSiteDataExact
import JSourceReplayStore

/-!
Expose preservation at the typed heap replay boundary. A Ready record
and a valid UTF-16 key suffice to construct the typed update, even in
cases where the stored value violates StateOK.
-/
namespace JsProof.JSCert.Typed.Invariant
open Concrete Total Total.Heap Values Source.HeapReplay
set_option maxRecDepth 18000
set_option maxHeartbeats 125000
set_option backward.match.sparseCases false
set_option Elab.async false

variable {s : E .t_state} {l : E .t_object_loc} {o : Objects.Object}
  {c m : T} {name : Text} {d : Objects.Descriptor} {v : Objects.Value}
  {n i : Nat}

theorem StateOK.ready_put (hs : StateOK s.val) (r : Ready s l o c m)
    (valid : Text.Valid name) (live : LiveDescriptor s.val d) :
    StateOK (r.put valid d).val ∧ Later s.val (r.put valid d).val :=
  hs.put_descriptor r.found live name

theorem StateOK.ready_put_iff (hs : StateOK s.val) (r : Ready s l o c m)
    (valid : Text.Valid name) (d : Objects.Descriptor) :
    StateOK (r.put valid d).val ↔ LiveDescriptor s.val d :=
  hs.put_descriptor_iff r.found name d

theorem StateOK.ready_fresh (hs : StateOK s.val) (r : Ready s l o c m)
    (valid : Text.Valid name) (value : Value s.val (.val v)) :
    StateOK (r.put valid (.fresh v)).val ∧ Later s.val (r.put valid (.fresh v)).val :=
  hs.put_fresh r.found value name

theorem StateOK.ready_erase (hs : StateOK s.val) (r : Ready s l o c m)
    (valid : Text.Valid name) :
    StateOK (r.erase valid).val ∧ Later s.val (r.erase valid).val :=
  hs.erase_descriptor r.found name

theorem StateOK.dangling_update (hs : StateOK s.val) (r : Ready s l o c m)
    (a : Allocation s.val n) (unused : n ≤ i) (valid : Text.Valid name) :
    let d : Objects.Descriptor := .fresh (.object (i + 65536))
    Ready (r.put valid d) l (o.put (.string name) d) c m ∧ ¬ StateOK (r.put valid d).val :=
  ⟨r.afterPut valid _,hs.put_dangling r.found a unused name⟩

end JsProof.JSCert.Typed.Invariant
