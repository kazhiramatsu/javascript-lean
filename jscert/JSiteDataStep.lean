import JSiteDataGuard

/-!
A successful storage guard is an exact state transition, not by itself
a proof that stored values belong to the intended JavaScript domain.
The two converses separate mere linkage from the extra ES5 condition.
-/
namespace JsProof.JSCert.Typed.Invariant
open Concrete Total Total.Heap Values
set_option maxRecDepth 18000
set_option maxHeartbeats 125000
set_option backward.match.sparseCases false
set_option Elab.async false
attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {s t : State} {l : E .t_object_loc} {k : E .t_string}
  {d : E .t_attributes} {b : E .t_bool} {x y z : T}

/-- An attribute record, with an ES5 data payload or callable accessors. -/
def ES5Attr (s a : T) : Prop := ∃ d, a = .attr d ∧ ES5Descriptor s d

theorem ES5Attr.attr {a : Objects.Descriptor} : ES5Attr x (.attr a) ↔ ES5Descriptor x a := by
  constructor
  · rintro ⟨_,eq,ok⟩
    cases eq
    exact ok
  · exact fun ok => ⟨_,rfl,ok⟩

theorem ES5Attr.live (h : ES5Attr x y) : Linked x y := by
  obtain ⟨d,rfl,safe⟩ := h
  exact safe.live

theorem ES5Attr.later (h : ES5Attr x y) (advance : Later x z) : ES5Attr z y := by
  obtain ⟨d,rfl,safe⟩ := h
  exact ⟨_,rfl,safe.later advance⟩

theorem RecordEdit.Stable.compose (a : Stable x y) (b : Stable y z) : Stable x z :=
  ⟨a.live.trans b.live,b.label.trans a.label,b.slots.trans a.slots,
    b.prototype.trans a.prototype,b.scope.trans a.scope,b.call.trans a.call⟩

theorem RecordEdit.Fixed.compose (a : Fixed x y) (b : Fixed y z) : Fixed x z :=
  ⟨fun i => (a.cells i).compose (b.cells i),b.env.trans a.env⟩

/-- Property edits keep both the state invariant and the stricter payload
    domain. The same references and accessor targets remain usable. -/
structure ES5Edit (before after : T) : Prop where
  state : StateOK after
  tables : ES5Tables after
  frame : RecordEdit.Fixed before after

theorem ES5Edit.later (h : ES5Edit x y) : Later x y := h.frame.later

theorem ES5Edit.check (h : ES5Edit x y) : checkTables y = true := h.state.checkTables_iff.mpr h.tables

theorem ES5Edit.refl (hs : StateOK x) (h : ES5Tables x) : ES5Edit x x :=
  ⟨hs,h,fun _ => RecordEdit.Stable.refl _,rfl⟩

theorem ES5Edit.compose (a : ES5Edit x y) (b : ES5Edit y z) : ES5Edit x z :=
  ⟨b.state,b.tables,a.frame.compose b.frame⟩

theorem StateOK.set_guard_iff (hs : StateOK s.val) (h : holds (F.object_set_property_5 s l k d t)) :
    StateOK t.val ↔ Linked s.val d.val := by
  obtain ⟨name,desc,o,c,m,_,ea,read,edit⟩ := hs.put_guard h
  rw [edit,ea]
  exact hs.put_descriptor_iff read name desc

theorem ES5Tables.set_guard_iff (all : ES5Tables s.val) (hs : StateOK s.val)
    (h : holds (F.object_set_property_5 s l k d t)) :
    ES5Edit s.val t.val ↔ ES5Attr s.val d.val := by
  obtain ⟨name,desc,o,c,m,_,ea,read,edit⟩ := hs.put_guard h
  obtain ⟨n,a⟩ := hs.allocation
  rw [edit,ea,ES5Attr.attr]
  constructor
  · intro post
    have written := RecordEdit.written a l.val (record (o.put (.string name) desc) c m)
    exact ((all l.val (bound_record read)).put_iff hs read name desc).mp
      (post.tables l.val (bound_record written))
  · intro safe
    obtain ⟨next,_,tables⟩ := all.put hs read name safe
    exact ⟨next,tables,RecordEdit.fixed (b:=o.put (.string name) desc) a read rfl⟩

theorem ES5Tables.erase_guard (all : ES5Tables s.val) (hs : StateOK s.val)
    (h : holds (F.object_rem_property_4 s l k t)) : ES5Edit s.val t.val := by
  obtain ⟨name,o,c,m,_,read,edit⟩ := hs.erase_guard h
  obtain ⟨n,a⟩ := hs.allocation
  obtain ⟨next,_,tables⟩ := all.erase hs read name
  rw [edit]
  exact ⟨next,tables,RecordEdit.fixed (b:=o.erase (.string name)) a read rfl⟩

theorem ES5Tables.extensible_guard (all : ES5Tables s.val) (hs : StateOK s.val)
    (h : holds (F.object_heap_set_extensible_4 b s l t)) : ES5Edit s.val t.val := by
  obtain ⟨o,c,m,read,edit⟩ := hs.extensible_guard h
  obtain ⟨n,a⟩ := hs.allocation
  let changed := {o with extensible:=b.val == yes}
  obtain ⟨next,later⟩ := hs.edit_record (b:=changed) read rfl
    (fun old => ⟨old.unique,old.prototype,old.own⟩)
  rw [edit]
  have after := RecordEdit.written a l.val (record changed c m)
  refine ⟨next,all.other a _ later (ES5Own.edited next after ?_),RecordEdit.fixed (b:=changed) a read rfl⟩
  intro key desc hit
  exact ((all l.val (bound_record read)).read (key:=key) read hit).later later

end JsProof.JSCert.Typed.Invariant
