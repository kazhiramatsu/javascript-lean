import JSourceAbruptPlaces

/-! A common source instance. Each target uses this with either dot
    notation or a computed string key. The heap can have any descriptors. -/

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

variable {raised : E .t_out} {req : E (.request .t_value)}
  {ans : E (.reply .t_value)} {entry : E .t_state} {a : E .t_resvalue}
  {lhs rhs : E .t_expr} {expr : E .t_ext_expr}

theorem Stops.receiver_targets (state : StateOK st.val)
    (self : IsObj (getObj st.val (loc i))) (valid : Text.Representable word)
    (cfg : Input) (strict : Bool) (places : List Bool) :
    Stops.Targets cfg (Receiver.context i strict) st
      (places.map (Receiver.access (HeapReplay.key valid.1))) st := by
  induction places with
  | nil => exact .nil _
  | cons dot rest ih =>
    have target := Receiver.target state self (key:=HeapReplay.key valid.1) rfl valid cfg strict dot
    let ref : E .t_resvalue := ⟨_, (Normal.reference target.reference).typed state⟩
    exact .cons (ref:=ref) target state ih

theorem Stops.chain_eq (valid : Text.Representable word) (places : List Bool) (rhs : E .t_expr) :
    Setter.chain valid places rhs =
      Stops.nest (places.map (Receiver.access (HeapReplay.key valid.1))) rhs := by
  induction places with
  | nil => rfl
  | cons dot rest ih =>
    change F.expr_assign_3 _ _ (Setter.chain valid rest rhs) =
      F.expr_assign_3 _ _ (Stops.nest (rest.map (Receiver.access (HeapReplay.key valid.1))) rhs)
    rw [ih]

theorem Stops.chain (state : StateOK st.val) (self : IsObj (getObj st.val (loc i)))
    (valid : Text.Representable word) (places : List Bool)
    (bad : Stops cfg st (Receiver.context i strict) rhs raised) :
    Stops cfg st (Receiver.context i strict) (Setter.chain valid places rhs) raised := by
  rw [Stops.chain_eq]
  exact Stops.enclose (Stops.receiver_targets state self valid cfg strict places) bad

theorem Stops.chain_run (state : StateOK st.val) (self : IsObj (getObj st.val (loc i)))
    (valid : Text.Representable word) (dot : Bool) (places : List Bool)
    (bad : Stops cfg st (Receiver.context i strict) rhs raised) :
    Execution.Derives cfg (.expr st (Receiver.context i strict)
      (Setter.chain valid (dot :: places) rhs) out) ↔ out = raised := by
  rw [Stops.chain_eq]
  exact Stops.expression (Stops.receiver_targets state self valid cfg strict (dot :: places)) bad

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Stops.receiver_targets
#print axioms JsProof.JSCert.Source.Stops.chain_eq
#print axioms JsProof.JSCert.Source.Stops.chain
#print axioms JsProof.JSCert.Source.Stops.chain_run
