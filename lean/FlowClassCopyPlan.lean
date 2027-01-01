import FlowLinear
import ObjectAssignPlan

/-! Translate the shared property-transfer program one request at a
    time. Failure can leave an updated heap and a nonempty event prefix.
    A missing request interpretation yields no terminating trace. -/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Flow.PropertyTransfer
open Objects (Heap ObjectId Key Object)
open Objects.Assign (Ops Event Request Trace)
open Linear (Code effect sequence machine runs_iff)
variable {S A B : Type}

abbrev Handler (S : Type) := ∀ {B : Type}, Request B → Code (Heap S) (Objects.Completion B)

def Handles (ops : Ops S) (run : Handler S) : Prop :=
  ∀ {B} (req : Request B) h, effect (run req) h = req.invoke ops h

abbrev Answer (A : Type) := Objects.Completion A × List Event

def compile (run : Handler S) : Objects.Assign.Plan A → Code (Heap S) (Answer A)
  | .done v => .done (.normal v,[])
  | .typeError => .done (.typeError,[])
  | .step r k =>
    (run r).bind fun
      | .typeError => .done (.typeError,[r.record .typeError])
      | .throwValue e => .done (.throwValue e,[r.record (.throwValue e)])
      | .normal x =>
        (compile run (k x)).bind fun after =>
          .done (after.1,r.record (.normal x)::after.2)

def pack (out : Trace S A) := ((out.result,out.events),out.heap)

variable {ops : Ops S} {run : Handler S} {h : Heap S}
    {p : Objects.Assign.Plan A} {t : Trace S A}

theorem compiled (ok : Handles ops run) (p : Objects.Assign.Plan A) (h : Heap S) :
    effect (compile run p) h = (p.run ops h).map pack := by
  induction p generalizing h with
  | done | typeError => rfl
  | step r k ih =>
    rw [compile,sequence,ok,Objects.Assign.Plan.run]
    cases r.invoke ops h with
    | none => rfl
    | some pair =>
      rcases pair with ⟨x|_|e,u⟩ <;> try rfl
      dsimp only
      change effect ((compile run (k x)).bind
        (fun after => .done (after.1,r.record (.normal x)::after.2))) u = _
      rw [sequence,ih x]
      cases (k x).run ops u <;> rfl

def Execution (run : Handler S) (h : Heap S) (p : Objects.Assign.Plan A) (out : Trace S A) :=
  VM.Trace Linear.expansion (VM.start (compile run p) h)
    (VM.start (.done (out.result,out.events)) out.heap)

theorem execution_iff (ok : Handles ops run) :
    Execution run h p t ↔ Objects.Assign.Executes ops h p t := by
  rw [Execution,VM.execution_iff,runs_iff,compiled ok,← Objects.Assign.run_iff]
  cases t
  cases p.run ops h with
  | none => exact ⟨fun bad => (by cases bad),fun bad => by cases bad⟩
  | some other =>
    cases other
    constructor <;> intro eq <;> cases eq <;> rfl

theorem unique {u} (ok : Handles ops run)
    (one : Execution run h p t) (two : Execution run h p u) : t = u :=
  ((execution_iff ok).mp one).deterministic ((execution_iff ok).mp two)

end JsProof.Flow.PropertyTransfer
