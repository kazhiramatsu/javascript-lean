import JSourceAbruptRead

/-! An operand includes GetValue. An exception from a getter and an
    exception from the expression itself both preclude a successful reply. -/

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

structure Stops (cfg : Input) (st : E .t_state) (cx : E .t_execution_ctx)
    (e : E .t_expr) (raised : E .t_out) : Prop where
  clean : e.val.ok = true
  jump : Receiver.Jump raised
  iff : ∀ ans, Execution.Derives cfg (.spec st cx (F.spec_expr_get_value_1 e) ans) ↔
    ans = abnormal .t_value raised

theorem Stops.of_expression (clean : e.val.ok = true) (jump : Receiver.Jump raised)
    (exactly : ∀ out, Execution.Derives cfg (.expr st cx e out) ↔ out = raised) :
    Stops cfg st cx e raised := by
  refine ⟨clean,jump,fun ans => ⟨?_,?_⟩⟩
  · intro run
    have code : (F.spec_expr_get_value_1 e).val = .node "spec_expr_get_value" [e.val] :=
      node_eq r724 (single_ok clean)
    generalize F.spec_expr_get_value_1 e = request at run code
    cases PropertyRef.Steps.at_spec_expr_get_value run code (Script.Global.quiet rfl) with
    | red_spec_expr_get_value _ _ term result _ eval tail =>
      have same : term = e := Subtype.ext (singleton (unwrap r724 code).2)
      subst term
      rw [(exactly _).mp eval] at tail
      exact jump.get.mp tail
  · rintro rfl
    exact .red_spec_expr_get_value _ _ _ _ _ ((exactly _).mpr rfl) (jump.get.mpr rfl)

theorem Stops.of_getter
    (left : Local.Target cfg entry cx e.val st (PropertyRef.raw i word strict))
    (state : StateOK st.val) (addr : l.val = loc i) (name : key.val = units word)
    (jump : Receiver.Jump raised)
    (get : ∀ o, Execution.Derives cfg (.expr st cx (F.spec_object_get_2 l key) o) ↔
      o = raised) :
    Stops cfg entry cx e raised :=
  ⟨left.source.clean,jump,fun _ => (Receiver.fetch left state addr name).trans (jump.reply get)⟩

theorem Stops.statement (h : Stops cfg st cx e raised) :
    Execution.Derives cfg (.stat st cx (F.stat_expr_1 e) out) ↔ out = raised := by
  rw [Receiver.statement h.clean]
  constructor
  · rintro ⟨value,read,last⟩
    rw [(h.iff _).mp read] at last
    exact h.jump.exit.mp last
  · exact fun eq => ⟨_,(h.iff _).mpr rfl,h.jump.exit.mpr eq⟩

theorem Stops.no_value (h : Stops cfg st cx e raised) (next : E .t_state) (value : E .t_value) :
    ¬ Execution.Derives cfg (.spec st cx (F.spec_expr_get_value_1 e) (F.ret_2 next value)) := by
  intro derived
  have reply : op {} "ret" [next.val,value.val] = .node "specret_out" [raised.val] :=
    congrArg Subtype.val ((h.iff _).mp derived)
  rw [compute_eq (v := answer next.val value.val) r486 (node_inputs reply) rfl] at reply
  exact (by decide : ("specret_val" : String) ≠ "specret_out") (T.node.inj reply).1

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Stops.of_expression
#print axioms JsProof.JSCert.Source.Stops.of_getter
#print axioms JsProof.JSCert.Source.Stops.statement
#print axioms JsProof.JSCert.Source.Stops.no_value
