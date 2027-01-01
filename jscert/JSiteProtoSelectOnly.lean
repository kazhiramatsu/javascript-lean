import JSiteProtoFresh
import JSiteProtoSelect
import JSiteArguments

/-!
Read back the state, address, and descriptor argument from every
successful second continuation. This also covers an arbitrary address
supplied in a continuation, even if it should not have been fresh.
-/
namespace JsProof.JSCert.Typed.Invariant.Prototype
open Concrete Total Total.Heap Values Window JsProof.JSCert.Source
set_option maxRecDepth 18000
set_option maxHeartbeats 125000
set_option backward.match.sparseCases false
set_option Elab.async false
attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {s t : State} {l : E .t_object_loc} {p : E .t_value} {i : Nat}
  {o : Objects.Object} {c m : T} {parent : Option Nat} {cfg : Input} {ctx : Typed.Context}
variable {n : Nat} {code : E .t_ext_expr} {out : E .t_out}

theorem unbox (eq : (F.value_object_1 l).val = loc i) : l.val = loc i := by
  have ok := Site.inputs "value_object" [l.val] ((congrArg T.ok eq).trans (by simp [loc,T.ok]))
  obtain ⟨j,addr⟩ := Stored.typed l.property (Site.first ok)
  exact addr.trans ((emitted addr).symm.trans eq)

theorem bound_unique (r : HeapReplay.Ready s l o c m) {obj : E .t_object}
    (holdsBy : holds (F.object_binds_3 s l obj)) : obj = loaded r := by
  have eq := ((Arguments.accepts (xs:=[s.val,l.val,obj.val])
    (b:=(getObj s.val l.val == obj.val)) r324 rfl).mp holdsBy).2
  exact Subtype.ext (((T.beq_iff _ _).mp eq).symm.trans r.found)

theorem last_result (hs : s.val.ok = true)
    (d : Execution.Derives cfg (.expr s ctx code out))
    (form : code.val = .node "spec_call_object_create_3" [loc i,undef]) :
    out.val = normalOut s.val (loc i) := by
  cases Steps.at_spec_call_object_create_3 d form (Script.Global.quiet rfl) with
  | red_spec_call_object_object_create_3_def _ _ _ v _ ne _ =>
    have same := (pair_args (unwrap r607 form).2).2
    exact False.elim (ne (Subtype.ext (same.trans undefined_box.symm)))
  | red_spec_call_object_object_create_3_undef _ _ ptr =>
    exact PropertyRef.out_eq hs (emitted (l:=ptr) (pair_args (unwrap r607 form).2).1)

theorem continuation_only (r : HeapReplay.Ready s l o c m)
    (addr : l.val = loc i) (val : p.val = edge parent)
    (d : Execution.Derives cfg (.expr t ctx code out))
    (form : code.val = .node "spec_call_object_create_2"
      [normalOut s.val (loc i),p.val,undef]) :
    out.val = normalOut (update r p).val (loc i) := by
  cases Steps.at_spec_call_object_create_2 d form (PropertyRef.quiet_result rfl) with
  | red_spec_call_object_object_create_2 old _ _ ptr obj newObj next proto props _ found edit store tail =>
    obtain ⟨first,same,arg⟩ := Control.triple (unwrap r606 form).2
    obtain ⟨state,object⟩ := PropertyRef.out_received (t:=old) (x:=F.value_object_1 ptr) first
    have oldEq : old = s := Subtype.ext state
    have ptrEq : ptr = l := Subtype.ext ((unbox (l:=ptr) object).trans addr.symm)
    have protoEq : proto = p := Subtype.ext same
    subst old
    subst ptr
    subst proto
    have objectEq := bound_unique r found
    subst obj
    subst newObj
    subst next
    apply last_result (ready r val).state tail
    change op {} "spec_call_object_create_3" [l.val,props.val] = _
    rw [addr,arg]
    exact node_eq r607 (by simp [loc,Concrete.undef,T.ok])

end JsProof.JSCert.Typed.Invariant.Prototype
