import FlowForOfCloseMethod

/-!
Emit next before pulling. A failure in next skips both result accesses.
An error in the value getter records done then value before propagating.
Generator pulls retain the new cursor and synchronize their open count.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ForOfCloseComposition
open Flow.Linear
open AnnexEvalComposition (Trace)
open ForOf (Exit Pull Scalar ReturnMethod ReturnResult Final)
open ForOfComposition (Closing Implements Actions Models Execution execution_iff)
open ForOf.Close (Lookup Producer Next Event Probe Seen CleanupFor)
variable {s t : World} {p : Program} {r : Final World}


def fields (out : Pull) : Code World Pull :=
  (emit .done).bind fun _ => (emit .value).bind fun _ => .done out

def protocol : Next → Code World Pull
  | .error err => .done (.failed err)
  | .valueError err => fields (.failed err)
  | .answer x => fields (.item x)

def proceed : Producer → Code World Pull
  | .object ob =>
    .read fun s =>
      if ob.starts then .write {s with starts := s.starts+1} (protocol ob.next)
      else protocol ob.next
  | _ => .read fun s =>
    (isolate s.g ForOfComposition.pull).bind fun pair =>
    .write {s with g := pair.2, starts := pair.2.opened} (
      match pair.1 with
      | .failed err => .done (.failed err)
      | .done => (emit .done).bind fun _ => .done .done
      | .item v => fields (.item v))

def pull (src : Producer) : Code World Pull := (emit .next).bind fun _ => proceed src

theorem protocol_eq (next : Next) (s : World) :
    effect (protocol next) s = some (ForOf.Close.protocol next s) := by
  cases next <;> rfl

theorem pull_eq (src : Producer) (s : World) :
    effect (pull src) s = some (ForOf.Close.pull src s) := by
  have next : effect (emit .next) s = some ((),s.emit .next) := rfl
  rw [pull,sequence,next,ForOf.Close.pull.eq_def]
  dsimp only [Bind.bind,Option.bind]
  cases src with
  | object ob =>
    dsimp only [proceed,effect]
    cases ob.starts <;> exact protocol_eq _ _
  | _ =>
    dsimp only [proceed,effect]
    rw [sequence,isolate_eq,ForOfComposition.pull_eq]
    dsimp only [Option.map,Bind.bind,Option.bind,effect]
    cases (s.emit .next).g.pull.1 <;> rfl

end JsProof.Test262.ForOfCloseComposition
