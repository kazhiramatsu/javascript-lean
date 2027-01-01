import JSiteDataRefGet
import JPreservationResult

/-!
Recover the heap and reference between expression evaluation and GetValue.
The intermediate heap need not be the entry heap or the final heap.
-/
namespace JsProof.JSCert.Typed.Invariant.PropertyRef
open Concrete Total Total.Heap Values Window
set_option maxRecDepth 18000
set_option maxHeartbeats 125000
set_option backward.match.sparseCases false
set_option Elab.async false
attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {s m t : State} {cfg : Input} {ctx : Typed.Context} {v : Objects.Value}
  {k : E .t_string} {l : E .t_object_loc} {i : Nat} {word : Text} {strict : Bool}
  {e : E .t_expr} {p : E (.request .t_value)} {reply : E (.reply .t_value)} 

theorem unref {item : E .t_resvalue}
    (h : (F.out_ter_2 m item).val = normalOut s.val (raw i word strict)) :
    m = s ∧ item.val = raw i word strict := by
  obtain ⟨same,eq⟩ := read_normal (t:=m.val) (x:=item.val) h
  refine ⟨Subtype.ext same, ?_⟩
  change asVal item.val = raw i word strict at eq
  generalize item.val = z at eq ⊢
  cases z <;> first | exact eq | cases eq

theorem middle (addr : l.val = loc i) (name : k.val = units word)
    (hs : t.val.ok = true)
    (only : ∀ out, Execution.Derives cfg (.expr m ctx (F.spec_object_get_2 l k) out) →
      out.val = normalOut t.val (.val v))
    (run : Execution.Derives cfg (.spec s ctx p reply))
    (shape : p.val = .node "spec_expr_get_value_1" [normalOut m.val (raw i word strict)]) :
    reply.val = answer t.val (.val v) := by
  cases Steps.at_spec_expr_get_value_1 run shape (quiet_result rfl) with
  | red_spec_expr_get_value_1 _ later _ item _ query =>
    obtain ⟨same,eq⟩ := unref (m:=later) (item:=item) (singleton (unwrap r725 shape).2)
    subst later
    apply force (strict:=strict) addr name hs only query
    change op {} "spec_get_value" [item.val] = _
    rw [eq]
    exact node_eq r762 (single_ok (clean i word strict))

theorem expression (addr : l.val = loc i) (name : k.val = units word)
    (hm : m.val.ok = true) (hs : t.val.ok = true)
    (target : ∀ out, Execution.Derives cfg (.expr s ctx e out) →
      out.val = normalOut m.val (raw i word strict))
    (only : ∀ out, Execution.Derives cfg (.expr m ctx (F.spec_object_get_2 l k) out) →
      out.val = normalOut t.val (.val v))
    (run : Execution.Derives cfg (.spec s ctx p reply))
    (shape : p.val = .node "spec_expr_get_value" [e.val]) :
    reply.val = answer t.val (.val v) := by
  cases Steps.at_spec_expr_get_value run shape (Script.Global.quiet rfl) with
  | red_spec_expr_get_value _ _ a out _ eval tail =>
    have same : a = e := Subtype.ext (singleton (unwrap r724 shape).2)
    subst a
    apply middle (strict:=strict) addr name hs only tail
    change op {} "spec_expr_get_value_1" [out.val] = _
    rw [target out eval]
    exact node_eq r725 (single_ok (by simp [normalOut,done,result,atom,emptyLab,T.ok,asVal,hm,raw,loc,units,flag]))

end JsProof.JSCert.Typed.Invariant.PropertyRef
