import JSourceSetterExit
import JSourceGetterObservation

/-! Run the pinned ordinary Set and strictSet algorithms. Observe the
    receiver, argument, call count, unchanged graph and exact completion. -/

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

inductive Setter.Example where
  | echo | thrower | missing

def Setter.Example.attr : Setter.Example → Descriptor
  | .echo => .accessor none (some 3) true true
  | .thrower => .accessor none (some 3) false false
  | .missing => .accessor (some 3) none true true

def Setter.Example.graph (sample : Setter.Example) (word : Text) : Objects.Heap Accessor.Log :=
  ⟨[{},({ prototype := some 0 } : Object).put (.string word) sample.attr,
    { prototype := some 1 },{ prototype := some 0 }],[]⟩

def Setter.Example.run (sample : Setter.Example) : Objects.Calls Accessor.Log :=
  match sample with
  | .echo | .missing => Accessor.Example.identity.run
  | .thrower => Accessor.Example.restricted.run

def Setter.Example.observation (sample : Setter.Example) (word : Text) (v : Objects.Value) :
    Objects.Outcome Accessor.Log Bool :=
  let h := sample.graph word
  let called := { h with extra := [(3,.object 2,[v])] }
  match sample with
  | .echo => (.normal true,called)
  | .thrower => (.typeError,called)
  | .missing => (.normal false,h)

theorem Setter.Example.search (sample : Setter.Example) (word : Text) :
    Objects.Search (sample.graph word) 2 (.string word) 2 (some ⟨1,sample.attr⟩) :=
  .parent (o := {prototype := some 1}) rfl rfl rfl
    (.own (o := ({prototype := some 0} : Object).put (.string word) sample.attr)
      rfl (Object.own_put _ _ _))

theorem Setter.Example.write (sample : Setter.Example) (word : Text) (v : Objects.Value) :
    Objects.Set sample.run (sample.graph word) 2 (.string word) v (.object 2) 2
      (sample.observation word v) := by
  refine ⟨_,sample.search word,?_⟩
  cases sample with
  | echo | thrower => exact .setter
  | missing => exact .missing

theorem Setter.Example.measured (sample : Setter.Example) (word : Text) (v : Objects.Value) :
    Objects.set sample.run (sample.graph word) 2 (.string word) v (.object 2) 2 =
      some (sample.observation word v) :=
  Objects.set_iff.mp (sample.write word v)

def Setter.assigned (strict : Bool) (v : Objects.Value) (w : Objects.Outcome Accessor.Log Bool) :
    Objects.Outcome Accessor.Log Objects.Value :=
  if strict then Objects.strictResult v w else w.map (fun _ => v)

theorem Setter.Example.strict_set (sample : Setter.Example) (word : Text) (v : Objects.Value) :
    Objects.strictSet sample.run (sample.graph word) 2 (.string word) v (.object 2) 2 =
      some (Setter.assigned true v (sample.observation word v)) := by
  rw [Objects.strictSet,sample.measured]
  rfl

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Setter.Example.search
#print axioms JsProof.JSCert.Source.Setter.Example.write
#print axioms JsProof.JSCert.Source.Setter.Example.measured
#print axioms JsProof.JSCert.Source.Setter.Example.strict_set
