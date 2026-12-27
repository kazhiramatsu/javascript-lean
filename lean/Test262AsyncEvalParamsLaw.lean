import Test262AsyncEvalParamsRun

/-!
Classification of the call result factors through actual declaration instantiation and the original global slot. Acceptance requires the right completion channel and a real declaration failure. A returned iterator cannot be mistaken for a caught synchronous exception.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncEvalParams
def exitKind (generator failed : Bool) : Completion :=
  if generator then (if failed then .thrown else .suspended) else .promise failed

theorem activation_kind {f : Function} {old : Global} {decl : Inner.Declaration} {r : Result}
    (h : f.invoke old decl = some r) :
    r.completion = exitKind f.generator (instantiate f decl.name == .syntaxError) := by
  rw [Function.invoke] at h
  dsimp only at h
  cases kind : instantiate f decl.name with
  | isolated => rw [kind] at h; cases h
  | caller =>
    rw [kind] at h
    cases h
    unfold normalAt exitKind
    cases f.generator <;> rfl
  | syntaxError =>
    rw [kind] at h
    cases h
    unfold failAt exitKind
    cases f.generator <;> rfl

theorem entered (f : Function) (old : Global) (decl : Inner.Declaration) :
    ∃ r, f.invoke old decl = some r := by
  rw [Function.invoke]
  dsimp only
  rw [classification]
  cases decl.name <;> exact ⟨_,rfl⟩

def Program.evaluate (p : Program) (old : Global) : Option Route := do
  p.observe old (← p.target.run old)

theorem Program.executed {p : Program} {decl : Inner.Declaration}
    (read : Inner.parse p.target.text = some decl) (old : Global) :
    p.evaluate old = route p.client p.expected true
      (exitKind p.target.generator (instantiate p.target decl.name == .syntaxError)) := by
  obtain ⟨r,called⟩ := entered p.target old decl
  rw [evaluate,Function.run,read]
  change (p.target.invoke old decl >>= _) = _
  rw [called]
  change p.observe old r = _
  rw [observe,unchanged_global called,unchanged,activation_kind called]

theorem inspected (r : Option Route) : r.any Route.check = true ↔ r.any Route.passed = true := by
  cases r with
  | none => exact Iff.rfl
  | some r => exact r.checked

theorem adjudicate (client : Client) (want : Constructor) (generator failed : Bool) :
    (route client want true (exitKind generator failed)).any Route.passed = true ↔
      generator = !client.promise ∧ failed = true ∧ want = .syntax := by
  cases client with
  | immediate => cases generator <;> cases failed <;> cases want <;> decide
  | rejection order => cases order <;> cases generator <;> cases failed <;> cases want <;> decide

theorem double_report (a : Attempt) :
    (Route.later false a).out.signals = [Async.undef,Async.undef] ∧
    ¬ (Route.later false a).driver.Passes := by
  refine ⟨rfl,?_⟩
  rw [Route.success]
  exact Bool.false_ne_true

theorem no_iterator_throw : exitKind true false = .suspended := rfl

end JsProof.Test262.AsyncEvalParams
