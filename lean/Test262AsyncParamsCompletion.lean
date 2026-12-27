import Test262AsyncParamsBody

/-!
FunctionDeclarationInstantiation runs before AsyncGeneratorStart. Its
abrupt completion therefore throws directly for a generator call. The
normal async-function algorithm rejects the already created capability
instead. A later body failure rejects the async function or its next
request in either case.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Test262.AsyncParams

inductive Native where
  | success (generator : Bool)
  | rejection (e : Fault)
  deriving DecidableEq

def Fault.value : Fault → Async.Value
  | .reference => .object 6
  | .test => .testError 7

def Native.outcome : Native → Async.Outcome
  | .success false => Async.unitResult
  | .success true => .fulfilled (.object 5)
  | .rejection e => .rejected e.value

inductive Completion where
  | thrown (e : Fault)
  | returnedGenerator
  | promise (result : Native)
  deriving DecidableEq

def Body.returned (g : Bool) (b : Body) : Native :=
  match b.fault with
  | some e => .rejection e
  | none => .success g

def finish (g : Bool) : Stage → Completion
  | .initFailed e => if g then .thrown e else .promise (.rejection e)
  | .suspended => .returnedGenerator
  | .advanced b => .promise (b.returned true)
  | .ordinary b => .promise (b.returned false)

def completed (p : Program) (e : Evaluation) :=
  finish p.form.generator (p.stage e.bound)

theorem abrupt {p : Program} {e : Evaluation} {fault : Fault}
    (failed : e.bound.fault = some fault) :
    completed p e =
      (if p.form.generator then .thrown fault else .promise (.rejection fault)) ∧
    (p.stage e.bound).entered = false ∧ (p.stage e.bound).count = 0 := by
  unfold completed
  rw [Program.stage,failed]
  exact ⟨rfl,rfl,rfl⟩

theorem thrown_iff (p : Program) (e : Evaluation) (fault : Fault) :
    completed p e = .thrown fault ↔ p.form.generator = true ∧ e.bound.fault = some fault := by
  unfold completed Program.stage
  cases e.bound.fault <;> cases p.form.generator <;> cases p.isAsync <;>
    simp [finish]

theorem waiting_iff (p : Program) (e : Evaluation) :
    completed p e = .returnedGenerator ↔
      e.bound.fault = none ∧ p.form.generator = true ∧ p.isAsync = false := by
  unfold completed Program.stage
  cases e.bound.fault <;> cases p.form.generator <;> cases p.isAsync <;>
    simp [finish]

theorem rejected_without_body {p : Program} {e : Evaluation}
    (regular : p.form.generator = false) (simple : p.definition.checks = []) (f : Fault) :
    completed p e = .promise (.rejection f) ↔ e.bound.fault = some f := by
  unfold completed Program.stage
  rw [regular]
  cases e.bound.fault with
  | none =>
    simp [finish,Program.body,simple,executeBody,Body.returned]
  | some err =>
    constructor
    · intro h; exact congrArg some (Native.rejection.inj (Completion.promise.inj h))
    · intro h
      exact congrArg (fun x => Completion.promise (.rejection x)) (Option.some.inj h)

theorem success_body {p : Program} {e : Evaluation} {g : Bool}
    (ok : completed p e = .promise (.success g)) :
    e.bound.fault = none ∧ p.form.generator = g ∧
    (p.stage e.bound).entered = true ∧ (p.stage e.bound).count = 1 ∧
    (p.body e.bound.world).fault = none := by
  unfold completed Program.stage at ok
  rw [Program.stage]
  cases ready : e.bound.fault <;> rw [ready] at ok
  · cases gen : p.form.generator <;> rw [gen] at ok
    · change Completion.promise ((p.body e.bound.world).returned false) = _ at ok
      rw [Body.returned] at ok
      cases accepted : (p.body e.bound.world).fault <;> rw [accepted] at ok
      · cases ok
        refine ⟨rfl,rfl,rfl,?_,rfl⟩
        change (p.body e.bound.world).called = 1
        rw [Body.called,accepted]
        rfl
      · cases ok
    · cases requested : p.isAsync <;> rw [requested] at ok
      · cases ok
      · change Completion.promise ((p.body e.bound.world).returned true) = _ at ok
        rw [Body.returned] at ok
        cases accepted : (p.body e.bound.world).fault <;> rw [accepted] at ok
        · cases ok
          refine ⟨rfl,rfl,rfl,?_,rfl⟩
          change (p.body e.bound.world).called = 1
          rw [Body.called,accepted]
          rfl
        · cases ok
  · cases gen : p.form.generator <;> rw [gen] at ok <;> cases ok

end JsProof.Test262.AsyncParams
