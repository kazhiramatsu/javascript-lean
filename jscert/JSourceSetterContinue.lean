import JSourceSetterOutcomes
import JPreservationLocalStatement

/-! A successful assignment becomes a reusable operand. It can be the
    right side of the next write, or a statement in an enclosing program. -/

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
variable {syntaxTree : T} {d : Datum}

theorem Setter.write
    (state : StateOK st.val) (target : Reference st.val (PropertyRef.raw j word strict))
    (value : Typed.Invariant.Value st.val x.val)
    (ptr : l.val = loc j) (name : key.val = units word)
    (put : ∀ written, Execution.Derives cfg (.expr st cx
      (F.spec_object_put_4 l key x (StringDefine.throwing strict)) written) ↔
        written = F.out_void_1 after)
    (final : StateOK after.val) (frame : Later st.val after.val) :
    Local.Write cfg st cx (PropertyRef.raw j word strict) x.val after := by
  let a : E .t_resvalue := ⟨_,(Normal.reference target).typed state⟩
  let request := F.spec_put_value_2 a x
  have code : request.val = .node "spec_put_value" [PropertyRef.raw j word strict,x.val] :=
    node_eq r855 (both_ok (PropertyRef.clean _ _ _) value.clean)
  have exactPut := fun w => (ObjectRef.put (a:=a) (st:=st) (cx:=cx) (cfg:=cfg) (out:=w)
    rfl ptr name (StringDefine.mode_eq strict) value.clean).trans (put w)
  refine ⟨state,.reference target,value,final,frame,⟨⟨request,_,code,void_result final,
    (exactPut _).mpr rfl⟩,?_⟩⟩
  intro e o run shape
  have same : e = request := Subtype.ext (shape.trans code.symm)
  subst e
  exact (congrArg Subtype.val ((exactPut _).mp run)).trans (void_result final)

theorem Setter.evaluation
    (left : Local.Target cfg entry cx lhs.val st (PropertyRef.raw j word strict))
    (right : Local.Evaluation cfg st cx rhs.val post x.val)
    (ptr : l.val = loc j) (name : key.val = units word)
    (put : ∀ written, Execution.Derives cfg (.expr post cx
      (F.spec_object_put_4 l key x (StringDefine.throwing strict)) written) ↔
        written = F.out_void_1 after)
    (final : StateOK after.val) (frame : Later post.val after.val) :
    Local.Evaluation cfg entry cx (F.expr_assign_3 lhs F.None_0 rhs).val after x.val := by
  rw [Local.assign_eq left.source.clean right.source.clean]
  exact left.assign right (Setter.write right.final (left.reference.later right.frame)
    right.result ptr name put final frame) (execution_projects cfg)

theorem Setter.Example.step (sample : Setter.Example) (valid : Text.Representable word)
    (strict dot : Bool) (ok : sample.fails strict = false)
    (right : Local.Evaluation cfg (sample.start valid.1) (Receiver.context 65538 strict)
      rhs.val (sample.start valid.1) x.val) :
    let s := sample.start valid.1
    let lhs := Receiver.access (HeapReplay.key valid.1) dot
    Local.Evaluation cfg s (Receiver.context 65538 strict) (F.expr_assign_3 lhs F.None_0 rhs).val
      s x.val := by
  intro s lhs
  have h := Accessor.final valid.1 sample.live
  have target := Receiver.target h.state (Receiver.child valid.1 sample.live)
    (key:=HeapReplay.key valid.1) rfl valid cfg strict dot
  apply Setter.evaluation (l:=addressOf 65538) (key:=HeapReplay.key valid.1)
    target right rfl rfl _ h.state (.refl _)
  intro w
  have put := sample.raw (cfg:=cfg) (cx:=Receiver.context 65538 strict) (out:=w)
    valid.1 right.result.clean strict
  simp only [ok,Bool.false_eq_true,ite_false] at put
  exact put

theorem Setter.Example.evaluation (sample : Setter.Example) (valid : Text.Representable word)
    (lit : Window.Literal syntaxTree (.val (.primitive d))) (cfg : Input) (strict dot : Bool)
    (ok : sample.fails strict = false) :
    let s := sample.start valid.1
    Local.Evaluation cfg s (Receiver.context 65538 strict) (Setter.source valid dot lit).val
      s (.val (.primitive d)) := by
  intro s
  rw [← StringPut.value (.primitive d)]
  exact sample.step valid strict dot ok (Setter.evaluate sample valid.1 lit cfg strict)

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Setter.write
#print axioms JsProof.JSCert.Source.Setter.evaluation
#print axioms JsProof.JSCert.Source.Setter.Example.step
#print axioms JsProof.JSCert.Source.Setter.Example.evaluation
