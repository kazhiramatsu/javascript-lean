import JSourceSetterExample
import JSourceRefPre
import JSourceRefPut
import JSourceRefThrow

/-! Evaluate the reference, evaluate the right side and only then
    select the property in the resulting heap. Do not look up the method
    in the heap from before the right-hand expression. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 4000000
set_option maxRecDepth 17000
set_option Elab.async false

set_option autoImplicit false

namespace JsProof.JSCert.Source
open Concrete Typed Values
open Objects hiding readDescriptor
open Typed.Total Typed.Total.Heap Typed.Invariant Typed.Invariant.Window
open Typed.Invariant.Script.Global Typed.Invariant.Script.GetSteps
open Typed.Invariant.Control Typed.Routing
open Restore (readDescriptor)

attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {cfg : Input} {st post : E .t_state} {cx : E .t_execution_ctx}
  {out : E .t_out} {i : Nat} {word : Text} {strict dot : Bool}
  {key : E .t_string} {e : E .t_expr} {l : E .t_object_loc}
  {desc : Descriptor} {x : E .t_value} {v : Objects.Value}

variable {raised reply : E .t_out} {expr : E .t_ext_expr}
  {item : E .t_value} {returned : Objects.Value} {b : E .t_bool}
  {g : Option Nat} {en co : Bool} {n : Nat}
variable {lhs rhs : E .t_expr} {entry after : E .t_state}
  {j : Nat}

theorem Setter.expression
    (left : Local.Target cfg entry cx lhs.val st (PropertyRef.raw j word strict))
    (right : Local.Evaluation cfg st cx rhs.val post x.val)
    (ptr : l.val = loc j) (name : key.val = units word) :
    Execution.Derives cfg (.expr entry cx (F.expr_assign_3 lhs F.None_0 rhs) out) ↔
      ∃ written, Execution.Derives cfg (.expr post cx
        (F.spec_object_put_4 l key x (StringDefine.throwing strict)) written) ∧
        Execution.Derives cfg (.expr post cx (F.expr_assign_5_2 x written) out) := by
  let a : E .t_resvalue := ⟨_,(Normal.reference left.reference).typed right.state⟩
  have clean : a.val.ok = true := PropertyRef.clean _ _ _
  rw [ObjectRef.source (a:=a) left right,ObjectRef.split right.final clean right.result.clean]
  exact exists_congr fun _ => and_congr_left' (ObjectRef.put (a:=a) rfl ptr name
    (StringDefine.mode_eq strict) right.result.clean)

theorem Setter.after_put
    (left : Local.Target cfg entry cx lhs.val st (PropertyRef.raw j word strict))
    (right : Local.Evaluation cfg st cx rhs.val post x.val)
    (ptr : l.val = loc j) (name : key.val = units word)
    (put : ∀ written, Execution.Derives cfg (.expr post cx
      (F.spec_object_put_4 l key x (StringDefine.throwing strict)) written) ↔ written = reply) :
    Execution.Derives cfg (.expr entry cx (F.expr_assign_3 lhs F.None_0 rhs) out) ↔
      Execution.Derives cfg (.expr post cx (F.expr_assign_5_2 x reply) out) := by
  rw [Setter.expression left right ptr name]
  constructor
  · rintro ⟨written,step,rest⟩
    exact (put _).mp step ▸ rest
  · exact fun rest => ⟨reply,(put _).mpr rfl,rest⟩

theorem Setter.returns_rhs
    (left : Local.Target cfg entry cx lhs.val st (PropertyRef.raw j word strict))
    (right : Local.Evaluation cfg st cx rhs.val post x.val)
    (ptr : l.val = loc j) (name : key.val = units word)
    (put : ∀ written, Execution.Derives cfg (.expr post cx
      (F.spec_object_put_4 l key x (StringDefine.throwing strict)) written) ↔
        written = F.out_void_1 after) (final : StateOK after.val) :
    Execution.Derives cfg (.expr entry cx (F.expr_assign_3 lhs F.None_0 rhs) out) ↔
      out = F.out_ter_2 after x :=
  (Setter.after_put left right ptr name put).trans
    (ObjectRef.complete final right.result.clean (void_result final))

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Setter.expression
#print axioms JsProof.JSCert.Source.Setter.after_put
#print axioms JsProof.JSCert.Source.Setter.returns_rhs
