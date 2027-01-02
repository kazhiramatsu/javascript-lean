import FlowTryWithAccess
import FlowTryFlowRun
import Test262TryWithObject

/-!
A name must resolve through the one with record in this projection.
Read and write each start from the post-resolution heap, without
performing a second Symbol.unscopables lookup.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TryWithComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
open TryFlowComposition (Implements Block)
open ThrowAlias (World str field invoke)
open Values (Text)
open TryWith (ctx objectRecord V)
variable {s t : World} {v : V} {x : String}

open Objects.Compound

def claim (x : String) : Code World Unit :=
  (WithEnvironment.has (ctx x) 1 true).bind fun
  | .normal true => .done ()
  | _ => .blocked "name not claimed by the with object"

theorem claim_eq (x : String) (s : World) : store (claim x) s = TryWith.claim x s := by
  rw [claim,store_bind,WithEnvironment.has_eq,TryWith.claim,Env.resolve]
  dsimp only [objectRecord]
  cases Env.has (ctx x) s (.object 1 true) with
  | none => rfl
  | some pair =>
    obtain ⟨result,t⟩ := pair
    cases result with
    | normal b => cases b <;> rfl
    | _ => rfl

theorem claim_iff : Trace (claim x) s () t ↔ TryWith.Claimed x s t := by
  rw [Trace,store_trace,claim_eq,TryWith.claimed_iff]

def retrieve (x : String) : Code World V :=
  (claim x).bind fun _ =>
    (WithEnvironment.load (ctx x) 1 true).bind fun
      | .normal (_,v) => .done v
      | _ => .blocked "with read failed"

theorem retrieve_eq (x : String) (s : World) : effect (retrieve x) s = TryWith.retrieve x s := by
  rw [retrieve,resume,claim_eq,TryWith.retrieve]
  apply continue_eq; intro t
  rw [sequence,WithEnvironment.load_eq]
  apply continue_eq; rintro ⟨answer,u⟩
  cases answer with
  | normal pair => cases pair; rfl
  | _ => rfl

theorem owner (read : Trace (retrieve x) s v t) :
    ∃ u r, Trace (claim x) s () u ∧
      Trace (WithEnvironment.load (ctx x) 1 true) u (.normal (r,v)) t := by
  rw [Trace,trace_iff,retrieve_eq] at read
  obtain ⟨u,r,has,got⟩ := TryWith.retrieve_owner read
  refine ⟨u,r,claim_iff.mpr has,?_⟩
  rw [Trace,trace_iff,WithEnvironment.load_eq]; exact got

def write (x : String) (v : V) : Code World Unit :=
  (claim x).bind fun _ =>
    (WithEnvironment.putBinding (ctx x) 1 v).bind fun
      | .normal _ => .done ()
      | _ => .blocked "with write failed"

theorem write_eq (x : String) (v : V) (s : World) :
    store (write x v) s = TryWith.store x v s := by
  rw [write,store_then,claim_eq,TryWith.store]
  apply continue_eq; intro t
  rw [store_bind,WithEnvironment.putBinding_eq]
  apply continue_eq; rintro ⟨answer,u⟩
  cases answer <;> rfl

theorem write_iff : Trace (write x v) s () t ↔
    ∃ u, Trace (claim x) s () u ∧
      Trace (WithEnvironment.putBinding (ctx x) 1 v) u (.normal ()) t := by
  rw [Trace,store_trace,write_eq,TryWith.store_iff]
  apply exists_congr; intro u
  rw [claim_iff,Trace,trace_iff,WithEnvironment.putBinding_eq]; exact Iff.rfl

end JsProof.Test262.TryWithComposition
