import JSourceAbruptModel

/-! Distinguish failures with equal exception classes by their call logs.
    Each unsuccessful chain retains exactly the innermost observation. -/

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

def Setter.Example.on_failure (sample : Setter.Example) (word : Text) (v : Objects.Value) :
    Objects.Heap Accessor.Log := (sample.observation word v).2

theorem Setter.Example.no_outer_call (sample : Setter.Example)
    (word : Text) (v : Objects.Value) (strict : Bool) (fails : sample.fails strict = true)
    (outer : List Bool) :
    Stops.finish sample.run word strict outer
      (Stops.write sample.run word strict v (sample.graph word)) =
      some (.typeError,sample.on_failure word v) := by
  rw [sample.inner]
  have inner : Setter.assigned strict v (sample.observation word v) =
      (.typeError,sample.on_failure word v) := by
    cases sample <;> cases strict <;> first | rfl | contradiction
  rw [inner,Stops.failed]

theorem Setter.Example.log_on_failure (sample : Setter.Example) (word : Text) (v : Objects.Value)
    (strict : Bool) (fails : sample.fails strict = true) :
    (sample.on_failure word v).extra =
      match sample with
      | .thrower => [(3,.object 2,[v])]
      | _ => [] := by
  cases sample <;> first | rfl | contradiction

def Accessor.failed_read (word : Text) : Objects.Heap Accessor.Log :=
  (Accessor.Example.restricted.observation word).2

theorem Accessor.no_outer_call (word : Text) (strict : Bool) (outer : List Bool) :
    let sample := Accessor.Example.restricted
    Stops.finish sample.run word strict outer
      (Objects.get sample.run (sample.graph word) 2 (.string word) (.object 2) 2) =
      some (.typeError,Accessor.failed_read word) := by
  intro sample
  rw [sample.measured]
  exact Stops.failed _ _ _ _ _

theorem Accessor.only_read (word : Text) :
    (Accessor.failed_read word).extra = [(3,.object 2,[])] := rfl

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Setter.Example.no_outer_call
#print axioms JsProof.JSCert.Source.Setter.Example.log_on_failure
#print axioms JsProof.JSCert.Source.Accessor.no_outer_call
#print axioms JsProof.JSCert.Source.Accessor.only_read
