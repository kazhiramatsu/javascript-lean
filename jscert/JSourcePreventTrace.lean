import JSourcePreventGraph

/-! Evaluate nested writes from the innermost operand outwards. Feed
    each assigned value and each resulting heap into the next setter. -/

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

open Typed.Invariant.Script.PreventSteps
variable {o : Object} {c m : T} {n j : Nat} {addr : E .t_object_loc}
  {expr : E .t_ext_expr} {a : E .t_object} {this arg : E .t_value}
  {b : E .t_bool} {argv : E (.seq .t_value)}
variable {g : Option Nat} {en co : Bool} {lhs rhs : E .t_expr}
  {entry middle : E .t_state} {k : Nat}

def Prevent.write (word : Text) (strict : Bool) (h : Prevent.World) (v : Objects.Value) :=
  if strict then Objects.strictSet Prevent.run h 2 (.string word) v (.object 2) 2
  else (Objects.set Prevent.run h 2 (.string word) v (.object 2) 2).map
    (Setter.assigned false v)

def Prevent.sequence (word : Text) (strict : Bool) :
    List Bool → Option (Objects.Outcome Accessor.Log Objects.Value)
  | [] => some (.normal (.object 2),Prevent.graph word true true [])
  | _ :: rest => do
    let (completion,h) ← Prevent.sequence word strict rest
    match completion with
    | .normal v => Prevent.write word strict h v
    | .typeError => some (.typeError,h)
    | .throwValue v => some (.throwValue v,h)

theorem Prevent.visit (word : Text) (strict a b : Bool) (log : Accessor.Log) :
    Prevent.write word strict (Prevent.graph word a b log) (.object 2) =
      some (.normal (.object 2),Prevent.graph word a false (Prevent.event 2 :: log)) := by
  cases strict <;> simp only [Prevent.write,Objects.strictSet,Prevent.edit_child,
    Bool.false_eq_true,ite_true,ite_false] <;> rfl

theorem Prevent.observation (word : Text) (strict : Bool) (accesses : List Bool) :
    Prevent.sequence word strict accesses = some (.normal (.object 2),
      Prevent.graph word true accesses.isEmpty
        (List.replicate accesses.length (Prevent.event 2))) := by
  induction accesses with
  | nil => rfl
  | cons dot rest ih =>
    rw [Prevent.sequence,ih]
    rw [List.length_cons,List.replicate_succ]
    exact Prevent.visit word strict true rest.isEmpty
        (List.replicate rest.length (Prevent.event 2))

theorem Prevent.trace (word : Text) (strict dot : Bool) (rest : List Bool) :
    ∃ h, Prevent.sequence word strict (dot :: rest) = some (.normal (.object 2),h) ∧
      h.extra = List.replicate (rest.length + 1) (Prevent.event 2) ∧
      Integrity.ordinary.extensible h 1 = some (.normal true,h) ∧
      Integrity.ordinary.extensible h 2 = some (.normal false,h) :=
  ⟨_,Prevent.observation word strict (dot :: rest),rfl,Prevent.flags word true false _⟩

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Prevent.visit
#print axioms JsProof.JSCert.Source.Prevent.observation
#print axioms JsProof.JSCert.Source.Prevent.trace
