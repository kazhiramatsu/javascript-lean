import JSiteExecution
import JSiteMatchingCases

/-!
Additional facts used before evaluating a previously open call.
The hypotheses on a proposed binding concern only its raw variables.
No success of the guard being evaluated is assumed.
-/
namespace JsProof.JSCert.Typed.Total.Site.Arguments
open Concrete
set_option maxRecDepth 18000
set_option maxHeartbeats 3200000
set_option backward.match.sparseCases false
set_option Elab.async false

theorem concat {a : Ty} (tracked : Stored.tracked a = true)
    (x y : E (.seq a)) (p : x.val.ok = true) (q : y.val.ok = true) :
    Safe (F.sym41 x y) := by
  obtain ⟨xs,ex⟩ := (Stored.typed x.property).1 tracked p
  obtain ⟨ys,ey⟩ := (Stored.typed y.property).1 tracked q
  exact total_sym41 x y p q xs ex ys ey

theorem append {a : Ty} (tracked : Stored.tracked a = true)
    (x y : E (.seq a)) (p : x.val.ok = true) (q : y.val.ok = true) :
    Safe (F.LibList_append_2 x y) := by
  obtain ⟨xs,ex⟩ := (Stored.typed x.property).1 tracked p
  obtain ⟨ys,ey⟩ := (Stored.typed y.property).1 tracked q
  exact total_LibList_append_2 x y p q xs ex ys ey

theorem chosen {a : Ty} {x y : E a} {p q : Prop}
    (ok : (choose p x y).val.ok = true) (l : x.val.ok = true → q) (r : y.val.ok = true → q) : q := by
  unfold choose at ok
  split at ok
  · exact l ok
  · exact r ok

theorem replaced (v5 v6 : E .t_attributes)
    (g1 : F.attributes_configurable_1 v5 = F.true_0)
    (g2 : (∃ local0 : E .t_attributes_data, v5 = F.attributes_data_of_1 local0 ∧
              v6 = F.attributes_accessor_of_attributes_data_1 local0) ∨
          (∃ local0 : E .t_attributes_accessor, v5 = F.attributes_accessor_of_1 local0 ∧
              v6 = F.attributes_data_of_attributes_accessor_1 local0)) :
    v6.val.ok = true := by
  rcases (Matching.match_red_spec_object_define_own_prop_6a_accept_2 v5 v6 g1).mp g2 with
    ⟨_,eq,_,_,ok⟩ | ⟨_,eq,_,_,ok⟩
  · exact transfer eq.2 ok.2
  · exact transfer eq.2 ok.2

end JsProof.JSCert.Typed.Total.Site.Arguments
