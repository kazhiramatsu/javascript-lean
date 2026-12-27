import Test262PromiseFollowLaws

/-!
Post-call statements read the projected arguments object and the caller's stored bindings. The source-level this comparison uses an ordinary no-receiver IIFE under the same effective Script mode.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.PromiseFollow
open GeneratorMeta (key str num)
open PromiseBirth (initial thisBinding)

def Program.start (p : Program) := setup initial p.input

def Term.read (strict : Bool) (s : Setup) (t : Result) : Term → Option V
  | .count => some (num t.count)
  | .receiver => some (t.receiver.getD .undef)
  | .argsType => some (str (t.world.typeof ((t.args.map Objects.Value.object).getD .undef)))
  | .argsLength => do t.world.data (← t.args) (key "length")
  | .arg => do t.world.data (← t.args) (key "0")
  | .expectedThis => some (thisBinding strict)
  | .object => some s.argument
  | .literal x => some (.primitive x)

def Check.holds (strict : Bool) (s : Setup) (t : Result) (c : Check) : Bool :=
  (c.left.read strict s t).any (fun x => (c.right.read strict s t).any (Properties.same x))

def succeeds (catches : Bool) : Objects.Completion V → Bool
  | .normal (.object _) => !catches
  | .throwValue (.object _) => catches
  | _ => false

def Program.accepts (p : Program) (strict : Bool) (o : Outcome) : Bool :=
  (p.catches || !p.checks.isEmpty) && succeeds p.catches o.result.answer &&
    p.checks.all (Check.holds strict p.start o.result) &&
    o.result.memory.tasks.queue.isEmpty && o.result.memory.tasks.unhandled.isEmpty

def Program.eval (p : Program) (strict : Bool) : Option Outcome :=
  run strict p.start {} 0 p.factory p.method

def Program.verify (p : Program) (strict : Bool) :=
  (p.eval strict).any (p.accepts strict)

def check (p : Program) : Bool := p.verify false && p.verify true

theorem successful_call {r c call t catches} (step : Apply r c call t)
    (good : succeeds catches t.answer = true) : catches = true ↔ call.body = .fail := by
  cases step with
  | fail _ eq => exact ⟨fun _ => eq,fun _ => good⟩
  | skip _ eq | increment _ eq | record _ eq =>
    rw [eq]
    cases catches
    · exact ⟨fun h => (by cases h),fun h => (by cases h)⟩
    · cases good

theorem accepted_checks {strict s t} (cs : List Check)
    (all : cs.all (Check.holds strict s t) = true) :
    ∀ c ∈ cs, c.holds strict s t = true := by
  intro c m
  induction cs with
  | nil => cases m
  | cons x xs ih =>
    rw [List.all_cons,Bool.and_eq_true] at all
    cases m with
    | head => exact all.1
    | tail _ m => exact ih all.2 m

end JsProof.Test262.PromiseFollow
