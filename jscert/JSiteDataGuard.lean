import JSiteDataInitial
import JSiteReachUpdate

/-!
Inverting the three heap edits used as true premises of the reduction rules.
Only the pre-state must already be well-formed. The returned equalities
describe the exact modified object, including the original class and slots.
-/
namespace JsProof.JSCert.Typed.Invariant
open Concrete Total Total.Heap Values
set_option maxRecDepth 18000
set_option maxHeartbeats 125000
set_option backward.match.sparseCases false
set_option Elab.async false
attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {s t : State} {l : E .t_object_loc} {k : E .t_string}
  {d : E .t_attributes} {b : E .t_bool}

theorem StateOK.modify_guard {name : String} {xs : List T} {before after owner : T}
    (hs : StateOK before) (f : Objects.Object → Objects.Object)
    (r : route name xs.length = some (name,xs.length,"compute"))
    (eq : compute {} name xs = some (flag ((modify (getObj before owner) f).ok &&
      store before owner (modify (getObj before owner) f) == after)))
    (h : op {} name xs = yes) :
    ∃ o c m, getObj before owner = record o c m ∧
      after = store before owner (record (f o) c m) := by
  have found := (Bool.and_eq_true _ _).mp ((Arguments.accepts r eq).mp h).2
  have update := ((T.beq_iff _ _).mp found.2).symm
  have live := Reach.modifiedKnown f found.1
  obtain ⟨o,c,m,read,_⟩ := (hs.domain _).mpr live
  rw [read] at update
  exact ⟨o,c,m,read,update⟩

theorem StateOK.put_guard (hs : StateOK s.val) (h : holds (F.object_set_property_5 s l k d t)) :
    ∃ name desc o c m, k.val = units name ∧ d.val = .attr desc ∧
      getObj s.val l.val = record o c m ∧
      t.val = store s.val l.val (record (o.put (.string name) desc) c m) := by
  have ready := Site.inputs "object_set_property" [s.val,l.val,k.val,d.val,t.val] (Site.positive h)
  obtain ⟨name,ek⟩ := Stored.typed k.property (Site.first (Site.rest (Site.rest ready)))
  obtain ⟨desc,ea⟩ := Stored.typed d.property (Site.first (Site.rest (Site.rest (Site.rest ready))))
  obtain ⟨o,c,m,read,edit⟩ := hs.modify_guard (name:="object_set_property")
    (xs:=[s.val,l.val,k.val,d.val,t.val]) (owner:=l.val) (after:=t.val)
    (fun o => o.put (.string name) desc) r364 (by rw [ek,ea]; rfl) h
  exact ⟨name,desc,o,c,m,ek,ea,read,edit⟩

theorem StateOK.erase_guard (hs : StateOK s.val) (h : holds (F.object_rem_property_4 s l k t)) :
    ∃ name o c m, k.val = units name ∧ getObj s.val l.val = record o c m ∧
      t.val = store s.val l.val (record (o.erase (.string name)) c m) := by
  have ready := Site.inputs "object_rem_property" [s.val,l.val,k.val,t.val] (Site.positive h)
  obtain ⟨name,ek⟩ := Stored.typed k.property (Site.first (Site.rest (Site.rest ready)))
  obtain ⟨o,c,m,read,edit⟩ := hs.modify_guard (name:="object_rem_property")
    (xs:=[s.val,l.val,k.val,t.val]) (owner:=l.val) (after:=t.val)
    (fun o => o.erase (.string name)) r360 (by rw [ek]; rfl) h
  exact ⟨name,o,c,m,ek,read,edit⟩

theorem StateOK.extensible_guard (hs : StateOK s.val)
    (h : holds (F.object_heap_set_extensible_4 b s l t)) :
    ∃ o c m, getObj s.val l.val = record o c m ∧
      t.val = store s.val l.val (record {o with extensible := b.val == yes} c m) :=
  hs.modify_guard (name:="object_heap_set_extensible") (xs:=[b.val,s.val,l.val,t.val])
    (fun o => {o with extensible:=b.val == yes}) r348 rfl h

end JsProof.JSCert.Typed.Invariant
