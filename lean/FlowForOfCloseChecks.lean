import FlowForOfClosePull
import FlowClassEvents

/-!
Read counter snapshots at the actual program points. A failed body
assertion yields a thrown Test262Error with its observation retained,
without incrementing the loop counter or attempting the requested exit.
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


def probe (q : Probe) : Code World Seen :=
  .read fun s => .done ⟨q,s.counter q.field⟩

def inspect := Flow.Events.compile probe

theorem inspect_eq (qs : List Probe) (s : World) :
    effect (inspect qs) s = some (ForOf.Close.inspect s qs,s) := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    rw [inspect,Flow.Events.compile,sequence,ForOf.Close.inspect]
    dsimp only [probe,effect,Bind.bind,Option.bind]
    rw [inspect] at ih
    rw [sequence,ih];rfl

def approve {W : Type} : List Seen → Code W Bool
  | [] => .done true
  | q::qs => .read fun _ =>
    if ForOf.sameNat q.actual q.probe.expected then approve qs else .done false

theorem approve_eq {W : Type} (qs : List Seen) (s : W) :
    effect (approve qs) s = some (ForOf.Close.approved qs,s) := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    rw [approve,effect,ForOf.Close.approved]
    cases ForOf.sameNat q.actual q.probe.expected with
    | false => rfl
    | true => exact ih

def body (p : Program) (v : Scalar) : Code World Exit :=
  (emit (.head v)).bind fun _ => .read fun before =>
    .write {before with head := some v} (
      (inspect p.during).bind fun seen => .read fun t =>
        .write {t with observed := t.observed ++ seen} (
          (approve seen).bind fun ok => if ok then
            .read fun u => .write {u with loops := u.loops+1} (
              .read fun last => .done (p.transfer.fill (some (.num last.loops))))
          else .done (.raised (.test none))))

theorem body_eq (p : Program) (v : Scalar) (s : World) :
    effect (body p v) s = some (ForOf.Close.doBody p v s) := by
  rw [body,sequence]
  have assigned : effect (emit (.head v)) s = some ((),s.emit (.head v)) := rfl
  rw [assigned]
  dsimp only [Bind.bind,Option.bind,effect]
  rw [sequence,inspect_eq]
  dsimp only [Bind.bind,Option.bind,effect]
  rw [sequence,approve_eq]
  unfold ForOf.Close.doBody
  dsimp only [Bind.bind,Option.bind,ForOf.Close.beforeBody]
  cases ForOf.Close.approved (ForOf.Close.inspect {s.emit (.head v) with head := some v} p.during) <;> rfl

def machine (p : Program) : Actions World :=
  ⟨pull p.producer,body p,hooks p.producer⟩

theorem model (p : Program) : Models (machine p) (ForOf.Close.engine p) :=
  ⟨pull_eq p.producer,body_eq p,hook_model p.producer⟩

end JsProof.Test262.ForOfCloseComposition
