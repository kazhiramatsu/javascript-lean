import JSourceReceiverContext

/-! A successful Get becomes an expression evaluation suitable for
    composition and a unique statement result. The post-state may
    contain effects, provided the live locations are preserved. -/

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


def Receiver.Observed (cfg : Input) (s : E .t_state) (cx : E .t_execution_ctx)
    (e : E .t_expr) (post : E .t_state) (v : Objects.Value) : Prop :=
  Local.Evaluation cfg s cx e.val post (.val v) ∧
    (∃ out, Execution.Derives cfg (.stat s cx (F.stat_expr_1 e) out)) ∧
    (∀ out, Execution.Derives cfg (.stat s cx (F.stat_expr_1 e) out) ↔
      out.val = normalOut post.val (.val v))

theorem Receiver.read
    (target : Local.Target cfg st cx e.val st (PropertyRef.raw i word strict))
    (addr : l.val = loc i) (name : key.val = units word)
    (after : StateOK post.val) (frame : Later st.val post.val)
    (value : Typed.Invariant.Value post.val (.val v))
    (get : ∀ o, Execution.Derives cfg (.expr st cx (F.spec_object_get_2 l key) o) ↔
      o.val = normalOut post.val (.val v)) :
    Receiver.Observed cfg st cx e post v := by
  let item : E .t_value := ⟨_,value.typed⟩
  have image : item.val = .val v := rfl
  have step := fun o => PropertyRef.read_statement (e := e) (out := o)
    target addr name target.state after.clean image get
  exact ⟨PropertyRef.read_evaluation target addr name target.state after frame value get,
    ⟨F.out_ter_2 post item, (step _).mpr (PropertyRef.out_eq after.clean image)⟩,step⟩

theorem Receiver.child (valid : Text.Valid word) (live : LiveDescriptor initial desc) :
    IsObj (getObj (Accessor.heap valid live).val (loc 65538)) := by
  rw [show getObj _ (loc 65538) = _ from (Accessor.child_ready valid live).found]
  exact (Accessor.child_fresh valid live).live

theorem Receiver.identity (valid : Text.Representable word) (cfg : Input) (strict dot : Bool) :
    let s := Accessor.reflected valid.1
    let e := Receiver.access (HeapReplay.key valid.1) dot
    Receiver.Observed cfg s (Receiver.context 65538 strict) e s (.object 65538) := by
  intro s e
  have state := (Accessor.final valid.1 Accessor.reflector_live).state
  have self := Receiver.child valid.1 Accessor.reflector_live
  exact Receiver.read (e := e) (l := addressOf 65538) (key := HeapReplay.key valid.1)
    (Receiver.target state self (key := HeapReplay.key valid.1) rfl valid cfg strict dot)
    rfl rfl state (.refl _) (.object self)
    (Accessor.child_get valid.1 cfg (Receiver.context 65538 strict)).2.1

theorem Receiver.no_getter (valid : Text.Representable word) (cfg : Input) (strict dot : Bool) :
    let s := Accessor.heap valid.1 Accessor.onlySet_live
    let e := Receiver.access (HeapReplay.key valid.1) dot
    Receiver.Observed cfg s (Receiver.context 65538 strict) e s .undef := by
  intro s e
  have state := (Accessor.final valid.1 Accessor.onlySet_live).state
  have self := Receiver.child valid.1 Accessor.onlySet_live
  exact Receiver.read (e := e) (l := addressOf 65538) (key := HeapReplay.key valid.1)
    (Receiver.target state self (key := HeapReplay.key valid.1) rfl valid cfg strict dot)
    rfl rfl state (.refl _) (.primitive .undef)
    (Accessor.setter_only valid.1 cfg (Receiver.context 65538 strict)).2

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Receiver.read
#print axioms JsProof.JSCert.Source.Receiver.child
#print axioms JsProof.JSCert.Source.Receiver.identity
#print axioms JsProof.JSCert.Source.Receiver.no_getter
