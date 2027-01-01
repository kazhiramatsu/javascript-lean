import JSiteDataRefResult

/-!
An object reference with a known ordinary result. Recover the object,
the name, and the strictness bit even from an arbitrary proof of the
request. No heap or ES5-value invariant is needed on the successful path.
-/
namespace JsProof.JSCert.Typed.Invariant.PropertyRef
open Concrete Total Total.Heap Values Window
set_option maxRecDepth 18000
set_option maxHeartbeats 125000
set_option backward.match.sparseCases false
set_option Elab.async false
attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {s t : State} {cfg : Input} {ctx : Typed.Context} {v : Objects.Value}
  {x : E .t_value} {k : E .t_string} {l : E .t_object_loc} {r : E .t_ref}
  {i : Nat} {word : Text} {strict : Bool} {reply : E (.reply .t_value)}

theorem request (h : r.val = raw i word strict) :
    (F.spec_get_value_1 r).val = .node "spec_get_value" [raw i word strict] := by
  change op {} "spec_get_value" [(F.resvalue_ref_1 r).val] = _
  rw [box h]
  exact node_eq r762 (single_ok (clean ..))

theorem unrequest (h : (F.spec_get_value_1 r).val = .node "spec_get_value" [raw i word strict]) :
    r.val = raw i word strict :=
  recover (singleton (unwrap (k:="spec_get_value") (xs:=[(F.resvalue_ref_1 r).val]) r762 h).2)

theorem no_value {item : E .t_value} :
    (F.spec_get_value_1 item).val ≠ .node "spec_get_value" [raw i word strict] :=
  fun h => distinct (v:=item) (singleton
    (unwrap (k:="spec_get_value") (xs:=[(F.resvalue_value_1 item).val]) r762 h).2)

theorem get (h : r.val = raw i word strict) (addr : l.val = loc i) (name : k.val = units word)
    (read : Execution.Derives cfg (.expr s ctx (F.spec_object_get_2 l k) (F.out_ter_2 t x))) :
    Execution.Derives cfg (.spec s ctx (F.spec_get_value_1 r) (F.ret_2 t x)) := by
  have same : F.ref_name_1 r = k := Subtype.ext ((key h).trans name.symm)
  exact .red_spec_ref_get_value_ref_b_has_not_primitive_base l s ctx r _ _ (property h)
    (base h addr) (nonprimitive h) (by rw [same]; exact read) (.red_spec_ref_get_value_ref_b_1 s t ctx x)

theorem force {p : E (.request .t_value)} (addr : l.val = loc i) (name : k.val = units word)
    (hs : t.val.ok = true)
    (only : ∀ out, Execution.Derives cfg (.expr s ctx (F.spec_object_get_2 l k) out) →
      out.val = normalOut t.val (.val v))
    (run : Execution.Derives cfg (.spec s ctx p reply))
    (shape : p.val = .node "spec_get_value" [raw i word strict]) : reply.val = answer t.val (.val v) := by
  cases Steps.at_spec_get_value run shape (Script.Global.quiet rfl) with
  | red_spec_ref_get_value_value _ _ val =>
    exact False.elim (no_value (item:=val) shape)
  | red_spec_ref_get_value_ref_a _ _ ref _ test _ =>
    exact False.elim (resolved (unrequest (r:=ref) shape) test)
  | red_spec_ref_get_value_ref_b_has_primitive_base _ _ _ ref _ _ _ _ test _ _ =>
    exact False.elim (nonprimitive (unrequest (r:=ref) shape) test)
  | red_spec_ref_get_value_ref_c _ _ _ ref _ _ env _ _ =>
    exact False.elim (no_env (unrequest (r:=ref) shape) env)
  | red_spec_ref_get_value_ref_b_has_not_primitive_base ptr _ _ ref out _ _ matchBase _ read tail =>
    have h := unrequest (r:=ref) shape
    have samePtr : ptr = l := Subtype.ext ((location h matchBase).trans addr.symm)
    have sameName : F.ref_name_1 ref = k := Subtype.ext ((key h).trans name.symm)
    rw [samePtr,sameName] at read
    have selected := only out read
    apply resume hs tail
    change op {} "spec_get_value_ref_b_1" [out.val] = _
    rw [selected]
    exact node_eq r763 (single_ok (normal_clean hs v))

theorem get_iff (h : r.val = raw i word strict) (addr : l.val = loc i) (name : k.val = units word)
    (hs : t.val.ok = true) (eq : x.val = .val v)
    (known : ∀ out, Execution.Derives cfg (.expr s ctx (F.spec_object_get_2 l k) out) ↔
      out.val = normalOut t.val (.val v)) :
    Execution.Derives cfg (.spec s ctx (F.spec_get_value_1 r) reply) ↔
      reply.val = answer t.val (.val v) := by
  constructor
  · exact fun run => force addr name hs (fun _ => (known _).mp) run (request h)
  · intro found
    have same : reply = F.ret_2 t x := Subtype.ext (found.trans (return_eq hs eq).symm)
    rw [same]
    exact get h addr name ((known _).mpr (out_eq hs eq))

end JsProof.JSCert.Typed.Invariant.PropertyRef
