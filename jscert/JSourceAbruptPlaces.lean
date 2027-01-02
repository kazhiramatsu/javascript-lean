import JSourceAbruptAssign

/-! Left sides are evaluated from left to right. They can select different
    references and change the heap. An innermost failure skips every write. -/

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

inductive Stops.Targets (cfg : Input) (cx : E .t_execution_ctx) :
    E .t_state → List (E .t_expr) → E .t_state → Prop where
  | nil (s : E .t_state) : Targets cfg cx s [] s
  | cons {s t u : E .t_state} {target : E .t_expr} {tail : List (E .t_expr)}
      {ref : E .t_resvalue} (left : Local.Target cfg s cx target.val t ref.val)
      (state : StateOK t.val) (rest : Targets cfg cx t tail u) :
      Targets cfg cx s (target :: tail) u

def Stops.nest (targets : List (E .t_expr)) (e : E .t_expr) : E .t_expr :=
  targets.foldr (fun target next => F.expr_assign_3 target F.None_0 next) e

theorem Stops.enclose {targets : List (E .t_expr)}
    (left : Stops.Targets cfg cx entry targets st) (right : Stops cfg st cx rhs raised) :
    Stops cfg entry cx (Stops.nest targets rhs) raised := by
  induction left with
  | nil => exact right
  | cons target valid rest ih => exact Stops.assign target valid (ih right)

theorem Stops.expression {targets : List (E .t_expr)}
    (left : Stops.Targets cfg cx entry (lhs :: targets) st)
    (right : Stops cfg st cx rhs raised) :
    Execution.Derives cfg (.expr entry cx (Stops.nest (lhs :: targets) rhs) out) ↔
      out = raised := by
  cases left with
  | cons target valid rest =>
    exact Stops.assignment target valid (Stops.enclose rest right)

theorem Stops.program {targets : List (E .t_expr)}
    (left : Stops.Targets cfg cx entry targets st) (right : Stops cfg st cx rhs raised) :
    Execution.Derives cfg (.stat entry cx (F.stat_expr_1 (Stops.nest targets rhs)) out) ↔
      out = raised :=
  (Stops.enclose left right).statement

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Stops.enclose
#print axioms JsProof.JSCert.Source.Stops.expression
#print axioms JsProof.JSCert.Source.Stops.program
