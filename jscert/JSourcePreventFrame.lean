import JSourcePreventTarget

/-! Readiness survives an update at another address. Repeating the
    update has no further effect, including on the concrete heap map. -/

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

theorem Prevent.frame {other : Object} {label methods : T}
    (r : HeapReplay.Ready st l o c m) (ok : StateOK st.val)
    (keep : HeapReplay.Ready st addr other label methods) (diff : addr.val ≠ l.val) :
    HeapReplay.Ready (Prevent.after r) addr other label methods := by
  have after := Prevent.ready r
  exact ⟨after.state,after.atHeap,keep.pointer,(Prevent.other r ok diff).trans keep.found,
    keep.valid⟩

theorem Prevent.twice (r : HeapReplay.Ready st l o c m) (ok : StateOK st.val) :
    Prevent.after (Prevent.ready r) = Prevent.after r := by
  apply Subtype.ext
  rw [Prevent.written,Prevent.written]
  obtain ⟨n,a⟩ := ok.allocation
  obtain ⟨objs,env,h⟩ := a.layout
  rw [h]
  let body := record (Prevent.closed o) c m
  change Heap.frame (putKey (putKey objs l.val body) l.val body) env n =
    Heap.frame (putKey objs l.val body) env n
  rw [StringGet.replace]

theorem Prevent.changed (r : HeapReplay.Ready st l o c m) (openObj : o.extensible = true) :
    Prevent.after r ≠ st := by
  intro eq
  have new := (Prevent.ready r).found
  rw [eq,r.found] at new
  have flag : Concrete.flag o.extensible = Concrete.flag false :=
    congrArg (fun body => slot body "object_extensible_") new
  rw [openObj] at flag
  cases flag

theorem Prevent.self_arg (ok : StateOK st.val) (live : IsObj (getObj st.val (loc i)))
    (cfg : Input) (strict : Bool) :
    Local.Evaluation cfg st (Receiver.context i strict) F.expr_this_0.val st
      (F.value_object_1 (addressOf i)).val := by
  have expr : F.expr_this_0.val = atom "expr_this" := by rfl'
  rw [expr,Property.receiver (by simp [addressOf,loc,T.ok])]
  have self := Receiver.live ok live strict
  apply Local.evaluated ok self (execution_projects cfg)
  rw [Receiver.binding]
  exact .receiver

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Prevent.frame
#print axioms JsProof.JSCert.Source.Prevent.twice
#print axioms JsProof.JSCert.Source.Prevent.changed
#print axioms JsProof.JSCert.Source.Prevent.self_arg
