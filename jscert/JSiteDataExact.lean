import JSiteData

/-!
An edit preserves liveness in *both* directions. In particular, the
new descriptor cannot make its own dangling targets live. LiveValue
checks linkage only, so it is weaker than ES5 Value on primitives.
-/
namespace JsProof.JSCert.Typed.Invariant
open Concrete Total Total.Heap Values RecordEdit
set_option maxRecDepth 18000
set_option maxHeartbeats 125000
set_option backward.match.sparseCases false
set_option Elab.async false

variable {s t l c m x y : T} {o b : Objects.Object} {d : Objects.Descriptor}
  {v : Objects.Value} {n i : Nat}

theorem RecordEdit.Stable.symm (h : Stable x y) : Stable y x :=
  ⟨h.live.symm,h.label.symm,h.slots.symm,h.prototype.symm,h.scope.symm,h.call.symm⟩

theorem RecordEdit.Fixed.symm (h : Fixed s t) : Fixed t s :=
  ⟨fun k => (h.cells k).symm,h.env.symm⟩

theorem RecordEdit.written (a : Allocation s n) (l x : T) : getObj (store s l x) l = x := by
  obtain ⟨objs,_,rfl⟩ := a.layout
  exact getKey_put objs l x _

theorem StateOK.record_body (hs : StateOK s) (read : getObj s l = record o c m) :
    LiveObject s o := by
  have h := (hs.readLinks (bound_record read)).2
  rw [read] at h
  simp only [record,Linked,LinkedAll] at h
  exact h.1

theorem StateOK.put_descriptor_iff (hs : StateOK s) (read : getObj s l = record o c m)
    (name : Text) (d : Objects.Descriptor) :
    StateOK (store s l (record (o.put (.string name) d) c m)) ↔ LiveDescriptor s d := by
  constructor
  · intro final
    obtain ⟨n,a⟩ := hs.allocation
    have keep := fixed (b := o.put (.string name) d) a read rfl
    have live := final.record_body (written a l _)
    exact keep.symm.later.descriptor (live.own _ d (Objects.Object.own_put ..))
  · exact fun live => (hs.put_descriptor read live name).1

theorem StateOK.put_data_iff (hs : StateOK s) (read : getObj s l = record o c m)
    (name : Text) (v : Objects.Value) (w e a : Bool) :
    StateOK (store s l (record (o.put (.string name) (.data v w e a)) c m)) ↔ LiveValue s v :=
  hs.put_descriptor_iff read name _

theorem StateOK.put_symbol (hs : StateOK s) (read : getObj s l = record o c m)
    (name : Text) (id : Nat) :
    ¬ StateOK (store s l (record (o.put (.string name) (.fresh (.symbol id))) c m)) := by
  intro final
  exact (hs.put_data_iff read name (.symbol id) true true true).mp final

theorem StateOK.put_dangling (hs : StateOK s) (read : getObj s l = record o c m)
    (a : Allocation s n) (unused : n ≤ i) (name : Text) :
    ¬ StateOK (store s l (record (o.put (.string name) (.fresh (.object (i + 65536)))) c m)) := by
  intro final
  have ref := (hs.put_data_iff read name (.object (i + 65536)) true true true).mp final
  exact a.future_object unused ((hs.domain _).mp ref)

theorem StateOK.put_accessor_iff (hs : StateOK s) (read : getObj s l = record o c m)
    (name : Text) (g w : Option Nat) (e a : Bool) :
    StateOK (store s l (record (o.put (.string name) (.accessor g w e a)) c m)) ↔
    LiveAccessor s g ∧ LiveAccessor s w :=
  hs.put_descriptor_iff read name _

end JsProof.JSCert.Typed.Invariant
