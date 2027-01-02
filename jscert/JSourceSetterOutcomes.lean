import JSourceSetterAgreement

/-! Relate whole sets of outcomes without a determinism premise.
    Each possible call result determines one assignment result. The input
    and output heaps of distinct branches need not coincide. -/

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

def Setter.Finish (cfg : Input) (st : E .t_state) (cx : E .t_execution_ctx)
    (x : E .t_value) (reply out : E .t_out) : Prop :=
  ∃ written, Execution.Derives cfg (.expr st cx (F.spec_object_put_5_1 reply) written) ∧
    Execution.Derives cfg (.expr st cx (F.expr_assign_5_2 x written) out)

def Setter.Transfer (x : E .t_value) (reply out : E .t_out) : Prop :=
  (Receiver.Jump reply ∧ out = reply) ∨
    ∃ (s : E .t_state) (item : E .t_value) (v : Objects.Value),
      StateOK s.val ∧ item.val = .val v ∧ Typed.Invariant.Value s.val (.val v) ∧
      reply = F.out_ter_2 s item ∧ out = F.out_ter_2 s x

theorem Setter.finish_iff (value : x.val.ok = true)
    (has : ∃ result, Setter.Transfer x reply result) :
    Setter.Finish cfg st cx x reply out ↔ Setter.Transfer x reply out := by
  constructor
  · rintro ⟨written,step,next⟩
    obtain ⟨_,⟨jump,_⟩ | ⟨s,item,v,ok,raw,live,rfl,_⟩⟩ := has
    · have same := (Setter.jump jump).mp step
      subst written
      exact .inl ⟨jump,(Setter.assign_jump value jump).mp next⟩
    · have same := (Setter.drop ok raw live).mp step
      subst written
      exact .inr ⟨s,item,v,ok,raw,live,rfl,(ObjectRef.complete ok value (void_result ok)).mp next⟩
  · rintro (⟨jump,rfl⟩ | ⟨s,item,v,ok,raw,live,rfl,rfl⟩)
    · exact ⟨_,(Setter.jump jump).mpr rfl,(Setter.assign_jump value jump).mpr rfl⟩
    · exact ⟨_,(Setter.drop ok raw live).mpr rfl,
        (ObjectRef.complete ok value (void_result ok)).mpr rfl⟩

theorem Setter.outcomes
    (left : Local.Target cfg entry cx lhs.val st (PropertyRef.raw j word strict))
    (right : Local.Evaluation cfg st cx rhs.val post x.val)
    (ptr : l.val = loc j) (valid : Text.Valid word) (name : key.val = units word)
    (path : Inherited.Path post word l (some (.accessor g (some i) en co)))
    (slots : Property.Methods post l)
    (validCall : ∀ reply, Setter.Call cfg post cx i l x reply →
      ∃ result, Setter.Transfer x reply result) :
    Execution.Derives cfg (.expr entry cx (F.expr_assign_3 lhs F.None_0 rhs) out) ↔
      ∃ reply, Setter.Call cfg post cx i l x reply ∧ Setter.Transfer x reply out := by
  rw [Setter.expression left right ptr name]
  have write := fun o => Setter.dispatch (out:=o) (cfg:=cfg) (cx:=cx) path right.final
    slots valid name right.result.clean (StringDefine.clean strict)
  constructor
  · rintro ⟨written,step,tail⟩
    obtain ⟨actual,call,finish⟩ := (write _).mp step
    exact ⟨actual,call,(Setter.finish_iff (cfg:=cfg) (st:=post) (cx:=cx)
      right.result.clean (validCall _ call)).mp ⟨written,finish,tail⟩⟩
  · rintro ⟨actual,call,finish⟩
    obtain ⟨written,step,tail⟩ := (Setter.finish_iff (cfg:=cfg) (st:=post) (cx:=cx)
      right.result.clean (validCall _ call)).mpr finish
    exact ⟨written,(write _).mpr ⟨actual,call,step⟩,tail⟩

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Setter.finish_iff
#print axioms JsProof.JSCert.Source.Setter.outcomes
