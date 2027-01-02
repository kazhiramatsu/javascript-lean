import FlowTryCatchFrame
import FlowClassRemove
import Test262TryDeleteBinding

/-!
Sloppy deletion needs a reference but no GetValue. The identifier
search can fail abruptly, find a lexical frame, find an object or
resolve to no record. Only the object case inspects a descriptor.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TryDeleteComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
open TryCatch (World V context scopes)
open TryCatchComposition (Statement Handler read read_eq catchAs catchAs_eq accept accept_iff)
open TryFlowComposition (Implements)
open Values (Text)
variable {s t : World} {name : String} {out : TryFlow.Result V}

open Objects.Compound
open AnnexConflictComposition (resolve resolution)

theorem remove_eq {S : Type} (id : Objects.ObjectId) (key : Objects.Key) (s : Objects.Heap S) :
    effect (Flow.OrdinaryAccess.remove id key) s = Objects.Deletion.remove s id key := by
  rw [implementation_eq (Flow.OrdinaryAccess.remove_iff ..),Properties.delete,
    Objects.Deletion.remove]
  cases s.node id <;> rfl

def erase (name : String) : Code World (Objects.Completion Bool) :=
  let c := context false name
  (resolve c scopes).bind fun
    | .typeError => .done .typeError
    | .throwValue err => .done (.throwValue err)
    | .normal none => .done (.normal true)
    | .normal (some (.frame _)) => .done (.normal false)
    | .normal (some (.object i _)) => Flow.OrdinaryAccess.remove i (.string c.name)

theorem erase_eq (name : String) (s : World) :
    effect (erase name) s = TryDelete.erase name s := by
  rw [erase,sequence,implementation_eq (resolution ..),TryDelete.erase,Objects.Deletion.run,
    TryDelete.binding]
  dsimp only
  cases Env.resolve (context false name) s scopes with
  | none => rfl
  | some pair =>
    obtain ⟨answer,u⟩ := pair
    cases answer with
    | normal found =>
      cases found with
      | none => rfl
      | some owner =>
        cases owner with
        | frame => rfl
        | object => exact remove_eq ..
    | _ => rfl

theorem erase_iff {answer} : Trace (erase name) s answer t ↔
    Objects.Deletion.Deletes TryDelete.hooks false (TryDelete.binding name) s (answer,t) := by
  rw [Trace,trace_iff,erase_eq,TryDelete.erase_iff]

theorem kept (name : String) (v : V) (rest : TryCatch.Frame) (s : World) :
    let t := TryCatch.enter s ((name,v)::rest)
    Trace (erase name) t (.normal false) t ∧ Trace (read false name) t (.normal (some v)) t :=
  ⟨erase_iff.mpr (TryDelete.kept name v rest s).1,
    trace_iff.mpr ((read_eq ..).trans (TryDelete.kept name v rest s).2)⟩

end JsProof.Test262.TryDeleteComposition
