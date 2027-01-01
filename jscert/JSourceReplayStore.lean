import JHeapKeys

/-! Construct post-states for arbitrary typed ordinary object record
edits. This file concerns the storage primitives, not the access checks
that must precede a JavaScript [[Set]] or [[Delete]] operation. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 3600000
set_option maxRecDepth 18000
set_option Elab.async false

namespace JsProof.JSCert.Source
open Concrete Typed Objects Values
open Typed.Total Typed.Total.Heap


structure HeapReplay.Ready (s : E .t_state) (l : E .t_object_loc)
    (o : Object) (c m : T) : Prop where
  state : s.val.ok = true
  atHeap : 0 < s.val.args.length
  pointer : l.val.ok = true
  found : getObj s.val l.val = record o c m
  valid : (record o c m).ok = true

variable {s t : E .t_state} {l : E .t_object_loc} {o : Object} {c m : T}
  {k : E .t_string} {name : Text} {a : E .t_attributes} {d : Descriptor}

theorem HeapReplay.descriptor (d : Descriptor) : Has .t_attributes (.attr d) := by
  cases d with
  | data v w e c =>
    let x : E .t_attributes_data := ⟨.attr (.data v w e c),.data v w e c⟩
    have h : (F.attributes_data_of_1 x).val = .attr (.data v w e c) := by
      change op {} "attributes_data_of" [.attr (.data v w e c)] = _
      simp only [op,T.ok,List.all_cons,List.all_nil]
      rfl
    exact h ▸ (F.attributes_data_of_1 x).property
  | accessor g h e c =>
    let x : E .t_attributes_accessor := ⟨.attr (.accessor g h e c),.accessor g h e c⟩
    have eq : (F.attributes_accessor_of_1 x).val = .attr (.accessor g h e c) := by
      change op {} "attributes_accessor_of" [.attr (.accessor g h e c)] = _
      simp only [op,T.ok,List.all_cons,List.all_nil]
      rfl
    exact eq ▸ (F.attributes_accessor_of_1 x).property

def HeapReplay.attribute (d : Descriptor) : E .t_attributes :=
  ⟨.attr d,HeapReplay.descriptor d⟩

theorem HeapReplay.Ready.typed (r : HeapReplay.Ready s l o c m) :
    Has .t_object (record o c m) :=
  r.found ▸ Has.readObj s.property l.property (r.found.symm ▸ r.valid)

theorem HeapReplay.Ready.ok (r : HeapReplay.Ready s l o c m) (b : Object) :
    (record b c m).ok = true := by
  have old := r.valid
  simp only [record,T.ok,List.all_cons,List.all_nil] at old ⊢
  exact old

theorem HeapReplay.Ready.written (r : HeapReplay.Ready s l o c m)
    {b : Object} (typed : Has .t_object (record b c m)) :
    let x : E .t_object := ⟨record b c m,typed⟩
    (F.object_write_3 s l x).val = store s.val l.val (record b c m) := by
  intro x
  change op {} "object_write" [s.val,l.val,record b c m] = _
  simp only [op,r.state,r.pointer,r.ok,List.all_cons,List.all_nil]
  rfl

theorem HeapReplay.Ready.next (r : HeapReplay.Ready s l o c m)
    {b : Object} (write : t.val = store s.val l.val (record b c m)) :
    HeapReplay.Ready t l b c m := by
  refine ⟨write.symm ▸ storeOK r.state r.pointer (r.ok b) r.atHeap,?_,r.pointer,?_,r.ok b⟩
  · rw [write]
    change 0 < (s.val.args.set 0 _).length
    rw [List.length_set]
    exact r.atHeap
  · rw [write]
    have updated : (store s.val l.val (record b c m)).atN 0 =
        putKey (s.val.atN 0) l.val (record b c m) := by
      change ((s.val.args.set 0 _)[0]?).getD _ = _
      rw [List.getElem?_set_self r.atHeap]
      rfl
    rw [getObj,updated,getKey_put]

theorem HeapReplay.Ready.put_has (r : HeapReplay.Ready s l o c m)
    (valid : Text.Valid name) (d : Descriptor) :
    Has .t_state (store s.val l.val (record (o.put (.string name) d) c m)) := by
  have placed := Has.objectUpdate r.typed (.utf16 name valid) (HeapReplay.descriptor d)
  rw [← r.written placed]
  exact (F.object_write_3 s l ⟨_,placed⟩).property

theorem HeapReplay.Ready.erase_has (r : HeapReplay.Ready s l o c m)
    (valid : Text.Valid name) :
    Has .t_state (store s.val l.val (record (o.erase (.string name)) c m)) := by
  have removed := Has.objectRemove r.typed (.utf16 name valid)
  rw [← r.written removed]
  exact (F.object_write_3 s l ⟨_,removed⟩).property

def HeapReplay.Ready.put (r : HeapReplay.Ready s l o c m)
    (valid : Text.Valid name) (d : Descriptor) : E .t_state :=
  ⟨_,r.put_has valid d⟩

def HeapReplay.Ready.erase (r : HeapReplay.Ready s l o c m)
    (valid : Text.Valid name) : E .t_state :=
  ⟨_,r.erase_has valid⟩

theorem HeapReplay.Ready.afterPut (r : HeapReplay.Ready s l o c m)
    (valid : Text.Valid name) (d : Descriptor) :
    HeapReplay.Ready (r.put valid d) l (o.put (.string name) d) c m :=
  r.next rfl

theorem HeapReplay.Ready.afterErase (r : HeapReplay.Ready s l o c m)
    (valid : Text.Valid name) :
    HeapReplay.Ready (r.erase valid) l (o.erase (.string name)) c m :=
  r.next rfl


end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.HeapReplay.descriptor
#print axioms JsProof.JSCert.Source.HeapReplay.Ready.typed
#print axioms JsProof.JSCert.Source.HeapReplay.Ready.ok
#print axioms JsProof.JSCert.Source.HeapReplay.Ready.written
#print axioms JsProof.JSCert.Source.HeapReplay.Ready.next
#print axioms JsProof.JSCert.Source.HeapReplay.Ready.put_has
#print axioms JsProof.JSCert.Source.HeapReplay.Ready.erase_has
#print axioms JsProof.JSCert.Source.HeapReplay.Ready.afterPut
#print axioms JsProof.JSCert.Source.HeapReplay.Ready.afterErase
