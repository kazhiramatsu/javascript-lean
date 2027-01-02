import JSourcePreventChain

/-! On the pinned object graph invoke the ordinary PreventExtensions
    operation, record the exact argument and retain the resulting heap. -/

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

abbrev Prevent.World := Objects.Heap Accessor.Log

def Prevent.graph (word : Text) (holder child : Bool) (log : Accessor.Log) : Prevent.World :=
  ⟨[{},({prototype := some 0, extensible := holder} : Object).put (.string word)
      (.accessor none (some 3) true true),
    {prototype := some 1, extensible := child},{prototype := some 0}],log⟩

def Prevent.run : Objects.Calls Accessor.Log := fun fn receiver args h =>
  let now := {h with extra := (fn,receiver,args) :: h.extra}
  match fn,args with
  | 3,[.object id] =>
    match Integrity.ordinary.prevent now id with
    | some (.normal true,t) => (.normal (.object id),t)
    | _ => (.typeError,now)
  | _,_ => (.typeError,now)

theorem Prevent.lookup (word : Text) (holder child : Bool) (log : Accessor.Log) :
    Objects.Search (Prevent.graph word holder child log) 2 (.string word) 2
      (some ⟨1,.accessor none (some 3) true true⟩) :=
  .parent (o:={prototype:=some 1,extensible:=child}) rfl rfl rfl
    (.own (o:=({prototype:=some 0,extensible:=holder} : Object).put (.string word)
      (.accessor none (some 3) true true)) rfl (Object.own_put _ _ _))

def Prevent.event (i : Nat) : Nat × Objects.Value × List Objects.Value :=
  (3,.object 2,[.object i])

theorem Prevent.edit_child (word : Text) (a b : Bool) (log : Accessor.Log) :
    Objects.set Prevent.run (Prevent.graph word a b log) 2 (.string word) (.object 2)
      (.object 2) 2 = some (.normal true,Prevent.graph word a false (Prevent.event 2 :: log)) :=
  Objects.set_iff.mp ⟨_,Prevent.lookup word a b log,.setter⟩

theorem Prevent.edit_holder (word : Text) (a b : Bool) (log : Accessor.Log) :
    Objects.set Prevent.run (Prevent.graph word a b log) 2 (.string word) (.object 1)
      (.object 2) 2 = some (.normal true,Prevent.graph word false b (Prevent.event 1 :: log)) :=
  Objects.set_iff.mp ⟨_,Prevent.lookup word a b log,.setter⟩

theorem Prevent.flags (word : Text) (a b : Bool) (log : Accessor.Log) :
    let h := Prevent.graph word a b log
    Integrity.ordinary.extensible h 1 = some (.normal a,h) ∧
      Integrity.ordinary.extensible h 2 = some (.normal b,h) :=
  ⟨rfl,rfl⟩

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Prevent.lookup
#print axioms JsProof.JSCert.Source.Prevent.edit_child
#print axioms JsProof.JSCert.Source.Prevent.edit_holder
#print axioms JsProof.JSCert.Source.Prevent.flags
