import JSourceReplayEdit
import JSourceReplayObserve

/-! The new typed state permits a complete subsequent lookup. It takes
the ordinary-attributes branch of the string method, without coercing
the property name. The last theorem instantiates this on a new box. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 15000
set_option Elab.async false

namespace JsProof.JSCert.Source
open Concrete

open Typed Objects Objects.Properties Erasure

open Total Restore

open Values
open JsProof.Test262.StringExotic
open JsProof.Test262.BoxedBrand (Receiver Family freshId State World)


open Typed.Total.Heap
variable {s : E .t_state} {l : E .t_object_loc} {o : Object} {c m : T}
  {name : Text} {d : Descriptor}

theorem HeapReplay.Ready.method (r : HeapReplay.Ready s l o c m)
    {a : Ty} {meth : E (.slot a)} {v : E a} {k t : String}
    (hm : meth.val = atom k) (hv : v.val = atom t)
    (slotEq : slot (record o c m) k = atom t) :
    holds (F.object_method_4 meth s l v) := by
  change op {} "object_method" [meth.val,s.val,l.val,v.val] = yes
  rw [hm,hv]
  have step : compute {} "object_method" [atom k,s.val,l.val,atom t] =
      some (flag (slot (getObj s.val l.val) k == atom t)) := by rfl
  rw [HeapReplay.holds_iff r349 step,r.found,slotEq,T.beq_iff]
  exact ⟨by simp [r.state,r.pointer,atom,T.ok],rfl⟩

theorem HeapReplay.Ready.string_read (r : HeapReplay.Ready s l o c m)
    (mode : slot (record o c m) "object_get_own_prop_" = atom "builtin_get_own_prop_string")
    (valid : Text.Valid name) (found : o.own (.string name) = some d) :
    StringReplay.LookupAt s l name (some d) := by
  let key := HeapReplay.key valid
  let attr := HeapReplay.attribute d
  let out := F.ret_2 s (F.full_descriptor_some_1 attr)
  have method : holds (F.object_method_4 F.object_get_own_prop__0 s l
      F.builtin_get_own_prop_string_0) := r.method rfl rfl mode
  have present := (r.property_iff valid (some d)).mpr found
  intro cfg cx
  refine ⟨key,out,rfl,?_,?_,?_⟩
  · exact Typed.Derives.red_spec_object_get_own_prop s cx l key _ _ method
      (Typed.Derives.red_spec_object_get_own_prop_string s cx l key _ _
        (Typed.Derives.red_spec_object_get_own_prop_1_default s cx l key _ _ present
          (Typed.Derives.red_spec_object_get_own_prop_2_some_data s cx l key attr))
        (Typed.Derives.red_spec_object_get_own_prop_string_1_attrs s s cx l key attr))
  · exact Execution.Derives.red_spec_object_get_own_prop s cx l key _ _ method
      (Execution.Derives.red_spec_object_get_own_prop_string s cx l key _ _
        (Execution.Derives.red_spec_object_get_own_prop_1_default s cx l key _ _ present
          (Execution.Derives.red_spec_object_get_own_prop_2_some_data s cx l key attr))
        (Execution.Derives.red_spec_object_get_own_prop_string_1_attrs s s cx l key attr))
  · have payload : (F.full_descriptor_some_1 attr).val = .attr d := by
      change op {} "full_descriptor_some" [.attr d] = _
      simp only [op,T.ok,List.all_cons,List.all_nil]
      rfl
    change op {} "ret" [s.val,(F.full_descriptor_some_1 attr).val] = _
    rw [payload]
    simp only [op,r.state,T.ok,List.all_cons,List.all_nil]
    rfl

def StringReplay.methods (u : Text) := ls [methodEntry,ByteIndex.slotEntry u]

theorem StringReplay.ready (u : Text) (ok : Text.Valid u) :
    HeapReplay.Ready (ByteIndex.state u ok) (ByteIndex.location u ok)
      {} sampleClass.val (StringReplay.methods u) :=
  ⟨ByteIndex.clean u,by change 0 < 3; decide,by change (loc 65537).ok = true; simp [loc,T.ok],
    ByteIndex.bound u,ByteIndex.clean_cell u⟩

def StringReplay.written {u : Text} (ok : Text.Valid u) (valid : Text.Valid name) (d : Descriptor) :=
  (StringReplay.ready u ok).put valid d

theorem StringReplay.read_after_write {u : Text} (ok : Text.Valid u)
    (valid : Text.Valid name) (d : Descriptor) :
    StringReplay.LookupAt (StringReplay.written ok valid d) (ByteIndex.location u ok) name (some d) :=
  ((StringReplay.ready u ok).afterPut valid d).string_read rfl valid (Object.own_put _ _ _)


end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.HeapReplay.Ready.method
#print axioms JsProof.JSCert.Source.HeapReplay.Ready.string_read
#print axioms JsProof.JSCert.Source.StringReplay.ready
#print axioms JsProof.JSCert.Source.StringReplay.read_after_write
