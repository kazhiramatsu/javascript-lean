import Test262BufferTargetOrder

/-!
Each read uses the parent on the allocated object. A prior replacement of
newTarget.prototype may have held any value, including the preceding trial's value.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.BufferTarget
open JsProof.Values JsProof.Objects JsProof.Objects.Buffers
open JsProof.Objects.Buffers.Build


inductive Observation where
  | parent (id : ObjectId)
  | rejected (kind : Build.Error)
  deriving Repr, DecidableEq, Lean.ToExpr

structure Trial where
  shared : Bool
  target : Target
  parameters : Arguments
  expected : Observation
  deriving Repr, DecidableEq, Lean.ToExpr

def Trial.request (t : Trial) := args t.shared t.target t.parameters

def observe : Observation → Step Fresh → Bool
  | .rejected e,(.error raised,_) => decide (raised = e)
  | .parent i,(.ok x,h) => decide ((h.node x.id).bind Object.prototype = some i)
  | _, _ => false

def attempt (t : Trial) :=
  if valid t.target then
    (create bounded t.request).filter (observe t.expected)
  else none

structure Attempt (t : Trial) (out : Step Fresh) : Prop where
  defined : Prepared t.request
  constructed : Created bounded t.request out
  matched : observe t.expected out = true

theorem request_target (t : Trial) : t.request.target = t.target := by
  obtain ⟨s,k,a,x⟩ := t
  cases a <;> rfl

theorem attempt_iff : attempt t = some out ↔ Attempt t out := by
  constructor
  · intro ok
    rw [attempt,← request_target] at ok
    split at ok
    · rename_i ready
      cases made : create bounded t.request with
      | none => rw [made] at ok;cases ok
      | some r =>
        rw [made] at ok
        cases seen : observe t.expected r with
        | false => simp only [Option.filter,seen] at ok;cases ok
        | true =>
          simp only [Option.filter,seen,ite_true,Option.some.injEq] at ok
          cases ok; exact ⟨(prepared_iff _).mp ready,create_iff.mp made,seen⟩
    · cases ok
  · intro yes
    rw [attempt,← request_target,ite_eq_left ((prepared_iff _).mpr yes.defined),
      create_iff.mpr yes.constructed]
    simp only [Option.filter,yes.matched,ite_true]

theorem Attempt.parent {t x h} (ok : Attempt t (.ok x,h)) :
    ∃ id, t.expected = .parent id ∧ (h.node x.id).bind Object.prototype = some id := by
  have good := ok.matched
  cases eq : t.expected with
  | rejected _ => rw [eq] at good;cases good
  | parent id =>
    rw [eq] at good
    exact ⟨_,rfl,of_decide_eq_true good⟩

abbrev Program := List Trial

def emptyArgs (p : Program) := p.any (fun t => t.parameters.arity == 0)

def execute : Program → Option (List (Step Fresh))
  | [] => some []
  | t :: ts =>
    match attempt t with
    | none => none
    | some r => (execute ts).map (r :: ·)

inductive History : Program → List (Step Fresh) → Prop where
  | nil : History [] []
  | next : Attempt t out → History ts os → History (t :: ts) (out :: os)

def run (_strict : Bool) := execute
def Runs (_strict : Bool) := History

theorem run_iff {strict p out} : run strict p = some out ↔ Runs strict p out := by
  unfold run Runs
  constructor
  · intro ok
    induction p generalizing out with
    | nil => cases ok;exact .nil
    | cons t ts ih =>
      rw [execute] at ok
      split at ok
      · cases ok
      · rename_i got
        cases tail : execute ts with
        | none => rw [tail] at ok;cases ok
        | some rs => rw [tail] at ok;cases ok;exact .next (attempt_iff.mp got) (ih tail)
  · intro yes
    induction yes with
    | nil => rfl
    | next first _ ih => rw [execute,attempt_iff.mpr first,ih];rfl

theorem History.count {p out} (steps : History p out) : out.length = p.length := by
  induction steps with
  | nil => rfl
  | next _ _ ih => exact congrArg Nat.succ ih

end JsProof.Test262.BufferTarget
