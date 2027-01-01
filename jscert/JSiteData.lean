import JPreservationAllocation
import JSiteReachSupply

/-!
Preservation under own-property edits to an existing ordinary record.
The theorem applies at the storage primitive after all JavaScript access
checks. In particular, it does not grant permission to overwrite a
non-writable property, nor require the edit to allocate a new key.
-/
namespace JsProof.JSCert.Typed.Invariant
open Concrete Total Total.Heap Values
set_option maxRecDepth 18000
set_option maxHeartbeats 125000
set_option backward.match.sparseCases false
set_option Elab.async false

variable {s t k l c m x : T} {o b : Objects.Object} {n : Nat}

/-- Any immediate component of a linked node is itself linked. -/
theorem linked_member {p : T} (live : Linked s x) (mem : p ∈ x.args) : Linked s p := by
  cases x with
  | node tag xs =>
    rw [Linked] at live
    change p ∈ xs at mem
    induction xs with
    | nil => cases mem
    | cons y ys ih =>
      rw [LinkedAll] at live
      rcases List.mem_cons.mp mem with rfl | rest
      · exact live.1
      · exact ih live.2 rest
  | _ => cases mem

theorem linked_component (live : Linked s x) (idx : n < x.args.length) :
    Linked s (x.atN n) := by
  apply linked_member live
  rw [T.atN,List.getElem?_eq_getElem idx]
  exact List.getElem_mem idx

theorem linked_read (live : Linked s x) (u : UniqueKeys x) (w : Mapped x)
    (key : Bound x k) (d : T) : Linked s k ∧ Linked s (getKey x k d) := by
  obtain ⟨p,pm,rfl⟩ := List.mem_map.mp key
  rw [getKey_member u pm]
  have pgood := linked_member live pm
  exact ⟨linked_component pgood (Nat.lt_trans Nat.zero_lt_one (w _ pm)),
    linked_component pgood (w _ pm)⟩

theorem StateOK.readLinks (hs : StateOK s) (live : Bound (s.atN 0) k) :
    Linked s k ∧ Linked s (getObj s k) := by
  obtain ⟨n,a⟩ := hs.allocation
  obtain ⟨_,_,rfl⟩ := a.layout
  exact linked_read (linked_component hs.linked (show 0 < 3 by decide)) a.objects.1 a.objects.2 live _

theorem bound_record (read : getObj s l = record o c m) : Bound (s.atN 0) l := by
  by_cases live : Bound (s.atN 0) l
  · exact live
  · unfold getObj at read
    rw [getKey_missing live] at read
    cases read

/-- Which observations must survive on every cell, including the edited one. -/
structure RecordEdit.Stable (x y : T) : Prop where
  live : IsObj x ↔ IsObj y
  label : y.atN 1 = x.atN 1
  slots : y.atN 2 = x.atN 2
  prototype : slot y "object_proto_" = slot x "object_proto_"
  scope : slot y "object_scope_" = slot x "object_scope_"
  call : slot y "object_call_" = slot x "object_call_"

open RecordEdit

theorem RecordEdit.Stable.refl (x : T) : Stable x x := ⟨Iff.rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem RecordEdit.Stable.edit (proto : b.prototype = o.prototype) :
    Stable (record o c m) (record b c m) := by
  refine ⟨?_,rfl,rfl,?_,rfl,rfl⟩
  · constructor <;> rintro ⟨z,d,r,h,dc,rc⟩ <;> cases h <;> exact ⟨_,_,_,rfl,dc,rc⟩
  · change (b.prototype.map loc).getD nullV = (o.prototype.map loc).getD nullV
    rw [proto]

structure RecordEdit.Fixed (s t : T) : Prop where
  cells : ∀ k, Stable (getObj s k) (getObj t k)
  env : t.atN 1 = s.atN 1

theorem RecordEdit.fixed (a : Allocation s n) (read : getObj s l = record o c m)
    (proto : b.prototype = o.prototype) :
    Fixed s (store s l (record b c m)) := by
  obtain ⟨objs,env,rfl⟩ := a.layout
  refine ⟨fun k => ?_,rfl⟩
  change Stable (getObj (frame objs env n) k)
    (getKey (putKey objs l (record b c m)) k (.fault "dangling"))
  by_cases same : k = l
  · rw [same,read,getKey_put]
    exact Stable.edit proto
  · rw [getKey_other (m := objs) a.objects.1 same]
    exact Stable.refl _

theorem RecordEdit.Fixed.later (h : Fixed s t) : Later s t := by
  refine ⟨fun i => (h.cells _).live.mp,fun k mem => h.env.symm ▸ mem,?_⟩
  intro i live
  refine ⟨(h.cells _).live.mp live.1,?_⟩
  change ∃ f, slot (getObj t (loc i)) "object_call_" = present f
  rw [(h.cells _).call]
  exact live.2

theorem RecordEdit.Fixed.ends (h : Fixed s t) (e : Ends s k) : Ends t k := by
  induction e with
  | root edge => exact .root (((h.cells _).prototype).trans edge)
  | next edge _ rest => exact .next (((h.cells _).prototype).trans edge) rest

theorem RecordEdit.Fixed.object (h : Fixed s t) (ok : ObjectAt s k) : ObjectAt t k := by
  have same := h.cells k
  refine ⟨same.live.mp ok.live,same.slots.symm ▸ ok.keys,same.slots.symm ▸ ok.slots,?_,
    h.ends ok.chain,?_⟩
  · rw [same.label]
    exact ok.label
  · rw [same.scope]
    exact ok.scope.imp_right fun ⟨lex,present,chain⟩ =>
      ⟨lex,present,chain.later h.later⟩

theorem StateOK.edit_record (hs : StateOK s) (read : getObj s l = record o c m)
    (proto : b.prototype = o.prototype) (change : LiveObject s o → LiveObject s b) :
    StateOK (store s l (record b c m)) ∧ Later s (store s l (record b c m)) := by
  obtain ⟨n,a⟩ := hs.allocation
  have key := bound_record read
  have old := hs.readLinks key
  have hold := old.2
  rw [read] at hold
  have linked : Linked s (record b c m) := by
    simp only [record,Linked,LinkedAll] at hold ⊢
    exact ⟨change hold.1,hold.2⟩
  have ok : (record b c m).ok = true := by
    have prev := (hs.domain l).mpr key
    rw [read] at prev
    exact ((RecordEdit.Stable.edit proto).live.mp prev).clean
  have clean : l.ok = true := by
    rcases a.objectKeys l key with ⟨_,_,rfl⟩ | ⟨_,_,_,rfl⟩ <;> simp [address,loc,T.ok]
  have f := RecordEdit.fixed a read proto
  obtain ⟨objs,env,rfl⟩ := a.layout
  refine ⟨⟨storeOK hs.clean clean ok (show 0 < 3 by decide),
    ⟨n,Reach.replaceObject a key _⟩,?_,hs.global,?_,?_⟩,f.later⟩
  · have links := f.later.linked _ hs.linked
    change Linked _ (frame (putKey objs l (record b c m)) env n)
    simp only [frame,Linked,LinkedAll,and_true] at links ⊢
    exact ⟨linked_put links.1 (f.later.linked _ old.1) (f.later.linked _ linked),links.2⟩
  · intro k hit
    exact f.object (hs.objects k ((Reach.keyset key _ k).mp hit))
  · exact fun k hit => (hs.records k hit).later f.later

theorem StateOK.put_descriptor {d : Objects.Descriptor}
    (hs : StateOK s) (read : getObj s l = record o c m)
    (safe : LiveDescriptor s d) (name : Text) :
    StateOK (store s l (record (o.put (.string name) d) c m)) ∧
    Later s (store s l (record (o.put (.string name) d) c m)) := by
  apply hs.edit_record (b := o.put (.string name) d) read rfl
  intro old
  refine ⟨old.unique.put _ _,old.prototype,?_⟩
  intro k δ found
  by_cases same : k = .string name
  · rw [same,Objects.Object.own_put] at found
    exact (Option.some.inj found) ▸ safe
  · rw [Objects.Object.own_put_other _ same] at found
    exact old.own k δ found

theorem StateOK.erase_descriptor (hs : StateOK s) (read : getObj s l = record o c m)
    (name : Text) :
    StateOK (store s l (record (o.erase (.string name)) c m)) ∧
    Later s (store s l (record (o.erase (.string name)) c m)) := by
  apply hs.edit_record (b := o.erase (.string name)) read rfl
  intro old
  refine ⟨old.unique.erase _,old.prototype,?_⟩
  intro k δ found
  by_cases same : k = .string name
  · rw [same,Objects.Object.own_erase] at found
    cases found
  · rw [Objects.Object.own_erase_other _ same] at found
    exact old.own k δ found

theorem StateOK.put_data {v : Objects.Value} (hs : StateOK s) (read : getObj s l = record o c m)
    (value : Value s (.val v)) (name : Text) (w e a : Bool) :
    StateOK (store s l (record (o.put (.string name) (.data v w e a)) c m)) ∧
    Later s (store s l (record (o.put (.string name) (.data v w e a)) c m)) :=
  hs.put_descriptor (d := .data v w e a) read value.linked name

theorem StateOK.put_fresh {v : Objects.Value} (hs : StateOK s) (read : getObj s l = record o c m)
    (value : Value s (.val v)) (name : Text) :
    StateOK (store s l (record (o.put (.string name) (.fresh v)) c m)) ∧
    Later s (store s l (record (o.put (.string name) (.fresh v)) c m)) :=
  hs.put_data read value name true true true

end JsProof.JSCert.Typed.Invariant
