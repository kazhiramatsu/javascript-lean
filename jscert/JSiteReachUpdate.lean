import JSiteReach

/-!
An unrestricted object write could remove a callable accessor. All
object replacements in the revised relation first read the old object
and then change its prototype, extensibility, or mapped-arguments slots.
The last case may sort slots so it uses uniqueness of the stored keys.
-/
namespace JsProof.JSCert.Typed.Reach
open Concrete Total Total.Heap
set_option maxRecDepth 18000
set_option maxHeartbeats 125000
set_option backward.match.sparseCases false
set_option Elab.async false

variable {a b c : T}

theorem Keeps.thenKeep (ab : Keeps a b) (bc : Keeps b c) : Keeps a c := by
  intro h
  obtain ⟨kb,eqb⟩ := ab h
  obtain ⟨kc,eqc⟩ := bc kb
  exact ⟨kc,eqc.trans eqb⟩

theorem changeRecord (x : T) (f : Objects.Object → Objects.Object) : Keeps x (modify x f) := by
  intro old
  refine ⟨?_,old.modify_call f⟩
  obtain ⟨o,cat,m,rfl,unique⟩ := old
  exact ⟨f o,cat,m,rfl,unique⟩

theorem otherSlot (x : T) (k : String) (v : T) (ne : k ≠ "object_call_") :
    Keeps x (setSlot x k v) := fun old => old.keep_call k v ne

theorem otherSlots (o : T) (xs : List (String × T))
    (ok : ∀ x ∈ xs, x.1 ≠ "object_call_") : Keeps o (setSlots o xs) := by
  induction xs generalizing o with
  | nil => exact fun old => ⟨old,rfl⟩
  | cons x xs ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp ok
    exact (otherSlot o x.1 x.2 head).thenKeep (ih _ tail)

theorem mapped (o m g h d r : T) :
    Keeps o (setSlots o [("object_parameter_map_",present m),("object_get_",g),
      ("object_get_own_prop_",h),("object_define_own_prop_",d),("object_delete_",r)]) := by
  apply otherSlots
  simp

theorem replace {k : String} {xs : List T} {before after : T}
    (r : route k xs.length = some (k,xs.length,"compute"))
    (eq : compute {} k xs = some after) (same : Keeps before after)
    (ok : (op {} k xs).ok = true) : Keeps before (op {} k xs) := by
  rw [Invariant.compute_eq r (Site.inputs k xs ok) eq]
  exact same

theorem prototype (o : E .t_object) (x : E .t_value)
    (ok : (F.object_set_proto_2 o x).val.ok = true) :
    Keeps o.val (F.object_set_proto_2 o x).val :=
  replace (k:="object_set_proto") (xs:=[o.val,x.val]) r365 rfl
    (changeRecord o.val fun a => {a with prototype:=if x.val == nullV then none else x.val.acc?.join}) ok

theorem extension (o : E .t_object) (b : E .t_bool)
    (ok : (F.object_with_extension_2 o b).val.ok = true) :
    Keeps o.val (F.object_with_extension_2 o b).val :=
  replace (k:="object_with_extension") (xs:=[o.val,b.val]) r368 rfl
    (changeRecord o.val fun a => {a with extensible:=b.val == yes}) ok

theorem arguments (o : E .t_object) (m : E .t_object_loc) (g : E .t_builtin_get)
    (h : E .t_builtin_get_own_prop) (d : E .t_builtin_define_own_prop) (r : E .t_builtin_delete)
    (ok : (F.object_for_args_object_6 o m g h d r).val.ok = true) :
    Keeps o.val (F.object_for_args_object_6 o m g h d r).val :=
  replace (k:="object_for_args_object") (xs:=[o.val,m.val,g.val,h.val,d.val,r.val])
    r339 rfl (mapped o.val m.val g.val h.val d.val r.val) ok

theorem replaced {s : State} {l : E .t_object_loc} {o old v : E .t_object}
    (read : holds (F.object_binds_3 s l old)) (eq : o = v)
    (same : v.val.ok = true → Keeps old.val v.val) (ok : o.val.ok = true) :
    Keeps (getObj s.val l.val) o.val := by
  have lookup : getObj s.val l.val = old.val :=
    (T.beq_iff _ _).mp ((Arguments.accepts (xs:=[s.val,l.val,old.val])
      (b:=getObj s.val l.val == old.val) r324 rfl).mp read).2
  rw [lookup,eq]
  exact same (eq ▸ ok)

end JsProof.JSCert.Typed.Reach
