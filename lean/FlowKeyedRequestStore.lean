import FlowKeyedInsertionInvoke
import FlowKeyedTableEval
import FlowLinearFrame
import FlowLinearChange
import Test262KeyedRequest

/-!
Lift ordinary collection operations into a store that also tracks
callback closures, invocation history and the last allocated error.
Declaration and reassignment use different freshness checks.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.KeyedRequestComposition
open Values Objects Flow.Linear KeyedRequest
open GeneratorMeta (V key flag num)
open KeyedTable (Reply Leaf Base)
open KeyedGate (Trace)
variable {s t : KeyedRequest.State} {i : ObjectId} {v self : V} {r : Reply}
  {b : Body} {cmd : Cmd} {e : KeyedRequest.Expr} {args : List V}
  {xs ys : List Cmd} {p : KeyedRequest.Program} {mode : Use} {strict : Bool}


abbrev Plan := Code KeyedRequest.State

def data : Projection KeyedTable.State KeyedRequest.State :=
  projection KeyedRequest.State.data (fun s d => {s with data := d})
    (fun _ _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl)

theorem data_frame {A : Type} {x : Code KeyedTable.State A} {a : A}
    (ok : Trace (data.lift id x) s a t) :
    Trace x s.data a t.data ∧ s.handlers = t.handlers ∧
      s.history = t.history ∧ s.raised = t.raised := by
  obtain ⟨ran,eq⟩ := (lift_trace data).mp ok
  have handlers := congrArg KeyedRequest.State.handlers eq
  have history := congrArg KeyedRequest.State.history eq
  have raised := congrArg KeyedRequest.State.raised eq
  exact ⟨ran,handlers,history,raised⟩

def leaf (x : Leaf) : Plan V := data.lift id (KeyedTableComposition.atom x)

theorem leaf_eq (s : KeyedRequest.State) (x : Leaf) :
    effect (leaf x) s = KeyedRequest.leaf s x := by
  rw [leaf,lift_eq,KeyedTableComposition.atom_eq,KeyedRequest.leaf]
  change (KeyedTable.value s.data x).map _ = _
  cases KeyedTable.value s.data x <;> rfl

def closure (b : Body) : Plan V :=
  .read fun s =>
    let arity := match b with | .capture _ => 1 | _ => 0
    let (i,h) := s.data.heap.allocate (ObjectBox.functionObject arity)
    .write {s with data := {s.data with heap := h},handlers := (i,b)::s.handlers} (.done (.object i))

theorem closure_eq (b : Body) (s : KeyedRequest.State) :
    effect (closure b) s = some (allocate s b) := rfl

def argument : Argument → Plan V
  | .value x => leaf x
  | .inlineFn b => closure b

theorem argument_eq (s : KeyedRequest.State) (a : Argument) :
    effect (argument a) s = KeyedRequest.argument s a := by
  cases a with
  | value x => exact leaf_eq ..
  | inlineFn b => exact closure_eq ..

def put (x : String) (v : V) : Plan Unit :=
  .read fun s => insist (KeyedTable.writable s.data .update x)
    (.write {s with data := KeyedTable.assign s.data .update x v} (.done ()))

theorem put_eq (x : String) (v : V) (s : KeyedRequest.State) :
    store (put x v) s = KeyedRequest.update s x v := by
  rw [put,store_read,store_test,KeyedRequest.update];rfl

def declare (binding : KeyedTable.Binding) (x : String) (v : V) : Plan Unit :=
  match binding with
  | .update => put x v
  | b => .read fun s => insist (ObjectBox.lookup s.data.heap x).isNone
      (.write {s with data := KeyedTable.assign s.data b x v} (.done ()))

theorem declare_eq (binding : KeyedTable.Binding) (x : String) (v : V) (s : KeyedRequest.State) :
    store (declare binding x v) s = KeyedRequest.declare s binding x v := by
  cases binding with
  | update => exact put_eq ..
  | _ =>
    dsimp only [declare,KeyedRequest.declare]
    rw [store_read,store_test];rfl

end JsProof.Test262.KeyedRequestComposition
