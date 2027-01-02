import FlowKeyedSetLoop
import FlowClassOrdinaryGet
import FlowLinearSnapshot
import ObjectKeyedConstructorLaws

/-!
Each property access walks the actual ordinary prototype chain and
retains the original receiver on accessors. Closing with a pending
throw retains that throw and commits the effects of return, including
a failing call or a failing lookup.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.KeyedConstruction
open Objects Flow.Linear
open Keyed.Constructor (Context Frame Action Origin Reason End)
open Assignment.Closing (Hooks)
open KeyedGate (Trace)
variable {S : Type} {ops : Hooks S} {ctx : Context} {h t : Heap S}
  {i : ObjectId} {p q : Frame} {n : Nat} {out : End S}


abbrev Dispatch (S : Type) := Flow.OrdinaryAccess.Dispatcher S Empty Empty

def dispatch (ops : Hooks S) : Dispatch S :=
  fun fn self args => .read fun h =>
    let (r,t) := ops.call fn self args h
    .write t (.done r)

theorem dispatches (ops : Hooks S) :
    Flow.OrdinaryAccess.Dispatches machine (dispatch ops) ops.call := by
  intro fn self args h r t
  rw [runs_iff]
  rfl

def read (ops : Hooks S) (i : ObjectId) (k : Key) : Code (Heap S) (Objects.Completion Objects.Value) :=
  .read fun h =>
  Flow.OrdinaryAccess.get (dispatch ops) i k (.object i) h.nodes.length

theorem read_eq (ops : Hooks S) (i : ObjectId) (k : Key) (h : Heap S) :
    effect (read ops i k) h = Objects.get ops.call h i k (.object i) h.nodes.length :=
  implementation_eq (Flow.OrdinaryAccess.get_iff (dispatches ops) ..) h

def finish (ops : Hooks S) (i : ObjectId) (why : Reason) (r : Objects.Completion Objects.Value) :
    Code (Heap S) (Objects.Completion Objects.Value) :=
  match r with
  | .normal (.object fn) => .read fun t =>
    if ops.callable t fn then
      (dispatch ops fn (.object i) []).bind fun _ => .done why.completion
    else .done why.completion
  | _ => .done why.completion

theorem finish_eq (ops : Hooks S) (i : ObjectId) (why : Reason) (r : Objects.Completion Objects.Value)
    (h : Heap S) : effect (finish ops i why r) h =
    some (Assignment.Closing.finish why.completion (Assignment.Closing.invoke ops i (r,h))) := by
  cases r with
  | normal v =>
    cases v with
    | object fn =>
      unfold finish
      rw [effect,Assignment.Closing.invoke]
      split <;> cases why <;> rfl
    | symbol => cases why <;> rfl
    | primitive d =>
      cases d <;> cases why <;> rfl
  | _ => cases why <;> rfl

def close (ops : Hooks S) (i : ObjectId) (why : Reason) : Code (Heap S) (Objects.Completion Objects.Value) :=
  (read ops i Assignment.Closing.returnKey).bind (finish ops i why)

theorem close_eq (ops : Hooks S) (i : ObjectId) (why : Reason) (h : Heap S) :
    effect (close ops i why) h = Assignment.Closing.close ops h i why.completion := by
  rw [close,Flow.Linear.sequence,read_eq,Assignment.Closing.close]
  apply continue_eq
  rintro ⟨r,u⟩;exact finish_eq ..

theorem close_iff {why : Reason} {r : Objects.Completion Objects.Value} :
    Trace (close ops i why) h r t ↔ Assignment.Closing.Closed ops h i why.completion (r,t) := by
  rw [Trace,trace_iff,close_eq,Assignment.Closing.close_iff]

theorem saved {why : Reason} {r : Objects.Completion Objects.Value} (did : Trace (close ops i why) h r t) :
    r = why.completion := by
  obtain ⟨_,_,eq⟩ := close_iff.mp did
  cases why <;> exact (congrArg Prod.fst eq).symm

end JsProof.Test262.KeyedConstruction
