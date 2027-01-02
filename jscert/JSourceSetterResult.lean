import JSourceSetterJump

/-! Only the setter's return value is discarded. Its heap survives
    a successful call, and an exception or divergence remains observable. -/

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

abbrev Setter.Call (cfg : Input) (st : E .t_state) (cx : E .t_execution_ctx)
    (i : Nat) (l : E .t_object_loc) (x : E .t_value) (answer : E .t_out) :=
  Execution.Derives cfg (.expr st cx
    (F.spec_call_3 (addressOf i) (F.value_object_1 l) (F.sym47 x F.nil_0)) answer)

theorem Setter.reduce
    (called : ∀ answer, Setter.Call cfg st cx i l x answer ↔ answer = reply) :
    Setter.Invoke cfg st cx i l x out ↔
      Execution.Derives cfg (.expr st cx (F.spec_object_put_5_1 reply) out) := by
  constructor
  · rintro ⟨r,call,next⟩
    exact (called r).mp call ▸ next
  · exact fun step => ⟨reply,(called _).mpr rfl,step⟩

theorem Setter.drop (ok : StateOK post.val) (actual : item.val = .val returned)
    (live : Typed.Invariant.Value post.val (.val returned)) :
    Execution.Derives cfg (.expr st cx
      (F.spec_object_put_5_1 (F.out_ter_2 post item)) out) ↔ out = F.out_void_1 post := by
  constructor
  · intro run
    have shape : (F.spec_object_put_5_1 (F.out_ter_2 post item)).val =
        .node "spec_object_put_5" [normalOut post.val (.val returned)] := by
      change op {} "spec_object_put_5" [(F.out_ter_2 post item).val] = _
      rw [PropertyRef.out_eq ok.clean actual]
      exact node_eq r849 (single_ok (Outcome.clean (.terminated ok (.normal (.value live)))))
    generalize F.spec_object_put_5_1 (F.out_ter_2 post item) = expr at run shape
    cases Property.at_spec_object_put_5 run shape (quiet_normal rfl ok (.value live)) with
    | red_spec_object_put_5_return _ t _ rv =>
      have same : t = post := Subtype.ext
        (Shape.read_slot rv.property (.value live) ok (singleton (unwrap r849 shape).2)).1
      rw [same]
  · rintro rfl
    exact .red_spec_object_put_5_return st post cx (F.resvalue_value_1 item)

theorem Setter.success
    (path : Inherited.Path st word l (some (.accessor g (some i) en co)))
    (ok : StateOK st.val) (slots : Property.Methods st l)
    (valid : Text.Valid word) (name : key.val = units word)
    (value : x.val.ok = true) (flag_ok : b.val.ok = true)
    (called : ∀ answer, Setter.Call cfg st cx i l x answer ↔ answer = F.out_ter_2 post item)
    (final : StateOK post.val) (actual : item.val = .val returned)
    (live : Typed.Invariant.Value post.val (.val returned)) :
    Execution.Derives cfg (.expr st cx (F.spec_object_put_4 l key x b) out) ↔
      out = F.out_void_1 post :=
  (Setter.dispatch path ok slots valid name value flag_ok).trans
    ((Setter.reduce called).trans (Setter.drop final actual live))

theorem Setter.failure
    (path : Inherited.Path st word l (some (.accessor g (some i) en co)))
    (ok : StateOK st.val) (slots : Property.Methods st l)
    (valid : Text.Valid word) (name : key.val = units word)
    (value : x.val.ok = true) (flag_ok : b.val.ok = true)
    (called : ∀ answer, Setter.Call cfg st cx i l x answer ↔ answer = raised)
    (bad : Receiver.Jump raised) :
    Execution.Derives cfg (.expr st cx (F.spec_object_put_4 l key x b) out) ↔ out = raised :=
  (Setter.dispatch path ok slots valid name value flag_ok).trans
    ((Setter.reduce called).trans (Setter.jump bad))

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Setter.reduce
#print axioms JsProof.JSCert.Source.Setter.drop
#print axioms JsProof.JSCert.Source.Setter.success
#print axioms JsProof.JSCert.Source.Setter.failure
