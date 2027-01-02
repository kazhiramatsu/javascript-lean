import JSourceSetterCan

/-! Recover the precise call from Put, including the original this
    value and the single right-hand argument. Keep its completion intact. -/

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

open Typed.Invariant.Script.AddSteps
variable {g setter parent : Option Nat} {en co : Bool}
  {expr : E .t_ext_expr} {b : E .t_bool} {n : Nat} {d : Option Descriptor}
  {k : E .t_string} {p : Getter}

def Setter.Invoke (cfg : Input) (st : E .t_state) (cx : E .t_execution_ctx)
    (i : Nat) (l : E .t_object_loc) (x : E .t_value) (out : E .t_out) : Prop :=
  ∃ reply, Execution.Derives cfg (.expr st cx
    (F.spec_call_3 (addressOf i) (F.value_object_1 l) (F.sym47 x F.nil_0)) reply) ∧
    Execution.Derives cfg (.expr st cx (F.spec_object_put_5_1 reply) out)

theorem Setter.four (ptr : l.val.ok = true)
    (run : Execution.Derives cfg (.expr st cx expr out))
    (code : expr.val = .node "spec_object_put_4" [l.val,l.val,key.val,x.val,b.val,
      answer st.val (readDescriptor (some (.accessor g (some i) en co)))]) :
    Setter.Invoke cfg st cx i l x out := by
  cases at_spec_object_put_4 run code (quiet rfl) with
  | red_spec_object_put_4_not_accessor_object _ t _ d _ _ _ _ _ data _ _ _ guard =>
    have no := (UniqueGet.returned (x:=t.val) (y:=d.val)
      (six (unwrap r848 code).2).2.2.2.2.2).2
    rcases guard with rfl | rfl
    · rw [missing_node] at no
      cases no
    · exact (Accessor.no_data data no).elim
  | red_spec_object_put_4_not_accessor_prim _ _ _ prim =>
    exact (Property.not_primitive ptr prim (six (unwrap r848 code).2).1).elim
  | red_spec_object_put_4_accessor _ t _ fn addr recv _ _ rhs _ a reply _ guard _ same call rest =>
    obtain ⟨recvEq,_,_,rhsEq,_,ret⟩ := six (unwrap r848 code).2
    obtain ⟨heap,attr⟩ := UniqueGet.returned (x:=t.val)
      (y:=(F.full_descriptor_some_1 (F.attributes_accessor_of_1 a)).val) ret
    have eq : (F.value_object_1 addr).val = loc i := by
      rw [← same,guard,Accessor.descriptor a attr,Setter.field]
      rfl
    have clean := single_arg (show (op {} "value_object" [addr.val]).ok = true by
      rw [show op {} "value_object" [addr.val] = (F.value_object_1 addr).val from rfl,eq]
      simp [loc,T.ok])
    have hs : t = st := Subtype.ext heap
    have ha : addr = addressOf i := Subtype.ext ((Property.receiver clean).symm.trans eq)
    have hr : recv = F.value_object_1 l := Subtype.ext (recvEq.trans (Property.receiver ptr).symm)
    have hx : rhs = x := Subtype.ext rhsEq
    subst t addr recv rhs
    exact ⟨reply,call,rest⟩

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Setter.four
