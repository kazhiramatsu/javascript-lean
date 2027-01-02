import JSourceAbruptGetter

/-! Evaluate the outer assignments with the pinned object operations.
    The chain uses Outcome.bind even when both accessor functions throw,
    so the final log distinguishes a read from a write. -/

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

abbrev Stops.Observation := Objects.Outcome Accessor.Log Objects.Value

def Stops.write (call : Objects.Calls Accessor.Log) (word : Text) (strict : Bool)
    (v : Objects.Value) (h : Objects.Heap Accessor.Log) : Option Stops.Observation :=
  if strict then Objects.strictSet call h 2 (.string word) v (.object 2) 2
  else (Objects.set call h 2 (.string word) v (.object 2) 2).map (Setter.assigned false v)

def Stops.finish (call : Objects.Calls Accessor.Log) (word : Text) (strict : Bool)
    (outer : List Bool) (inner : Option Stops.Observation) : Option Stops.Observation :=
  outer.foldr (fun _ later =>
    later.bind (fun result => Objects.Outcome.bind result (Stops.write call word strict))) inner

theorem Stops.failed (call : Objects.Calls Accessor.Log) (word : Text) (strict : Bool)
    (outer : List Bool) (h : Objects.Heap Accessor.Log) :
    Stops.finish call word strict outer (some (.typeError,h)) = some (.typeError,h) := by
  induction outer with
  | nil => rfl
  | cons dot rest ih =>
    unfold Stops.finish at *
    rw [List.foldr_cons,ih]
    rfl

theorem Stops.thrown_value (call : Objects.Calls Accessor.Log) (word : Text) (strict : Bool)
    (outer : List Bool) (v : Objects.Value) (h : Objects.Heap Accessor.Log) :
    Stops.finish call word strict outer (some (.throwValue v,h)) = some (.throwValue v,h) := by
  induction outer with
  | nil => rfl
  | cons dot rest ih =>
    unfold Stops.finish at *
    rw [List.foldr_cons,ih]
    rfl

theorem Stops.pending (call : Objects.Calls Accessor.Log) (word : Text) (strict : Bool)
    (outer : List Bool) : Stops.finish call word strict outer none = none := by
  induction outer with
  | nil => rfl
  | cons dot rest ih =>
    unfold Stops.finish at *
    rw [List.foldr_cons,ih]
    rfl

theorem Setter.Example.inner (sample : Setter.Example) (word : Text) (strict : Bool)
    (v : Objects.Value) :
    Stops.write sample.run word strict v (sample.graph word) =
      some (Setter.assigned strict v (sample.observation word v)) := by
  cases strict
  · simp only [Stops.write,Bool.false_eq_true,ite_false,sample.measured,Option.map_some]
  · exact sample.strict_set word v

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Stops.failed
#print axioms JsProof.JSCert.Source.Stops.thrown_value
#print axioms JsProof.JSCert.Source.Stops.pending
#print axioms JsProof.JSCert.Source.Setter.Example.inner
