import JSiteWitness
import JSiteSymbol

/-!
The similarly named get and get_own_prop witnesses have different
producers. The latter can be produced by a failed read, even though
the former is intrinsically clean. No accepted rule is inferred from
a failed guard.
-/
namespace JsProof.JSCert.Typed.Witness
open Concrete Total
set_option maxRecDepth 18000
set_option maxHeartbeats 3200000
set_option backward.match.sparseCases false
set_option Elab.async false

theorem readClean (x : E .t_builtin_get) : x.val.ok = true := total x rfl

theorem optionalCall (x : E (.opt (.opt .t_call))) : x.val.ok = true := total x rfl

theorem uncheckedRead :
    ∃ method : E .t_builtin_get_own_prop, method.val.ok = false ∧
      ∀ s : State, ∀ l : E .t_object_loc, ¬ Safe (F.object_method_4 F.object_get_own_prop__0 s l method) := by
  let b := Inspection.predicate
  let v := F.value_prim_1 (F.prim_bool_1 b)
  let o := F.object_new_2 v F.lit2
  let method := F.object_get_own_prop__1 o
  have failed : method.val.ok = false := by
    cases test : method.val.ok with
    | false => rfl
    | true =>
      have obj := Site.first (Site.inputs "object_get_own_prop_" [o.val] test)
      have val := Site.first (Site.inputs "object_new" [v.val,F.lit2.val] obj)
      have prim := Site.first (Site.inputs "value_prim" [(F.prim_bool_1 b).val] val)
      have good := Site.first (Site.inputs "prim_bool" [b.val] prim)
      exact False.elim (Bool.false_ne_true (Inspection.ko.symm.trans good))
  refine ⟨method, failed, ?_⟩
  intro s l h
  have args := Site.inputs "object_method"
    [F.object_get_own_prop__0.val,s.val,l.val,method.val] h.2
  exact Bool.false_ne_true (failed.symm.trans (Site.first (Site.rest (Site.rest (Site.rest args)))))

end JsProof.JSCert.Typed.Witness
