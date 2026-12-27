import Test262AsyncElementsCore
import Test262AsyncElementsRich

/-!
Both callback languages use the same class store. Computed keys retain
their resolved binding environment. A generator call through a static
getter receives the constructor, the lexical private method table and
the post-observation heap.
-/
set_option backward.match.sparseCases false
set_option Elab.async false

namespace JsProof.Test262.AsyncElements
open Values Classes

def checkFields (env : Fields.Env) (checks : List Fields.Check) (h : Store) :
    Option Store := do
  let (_,after) ← Fields.execute env h checks
  return after

def checkPrivate (table : PrivateGenerator.Table) (checks : List PrivateGenerator.Check)
    (h : Store) : Option Store := do
  let (_,after) ← PrivateGenerator.execute ⟨table,h⟩ checks
  return after.heap

def Rich.run (p : Rich) (f : Apply) : Option Store := do
  match p.body with
  | .fields subject checks =>
    let (env,h) ← subject.start
    p.method.observe f h p.expected (checkFields env checks)
  | .privateGenerators subject checks =>
    let w ← subject.start
    p.method.observe f w.heap p.expected (checkPrivate w.table checks)

def Rich.Success (p : Rich) (f : Apply) (last : Store) : Prop :=
  match p.body with
  | .fields subject checks =>
    ∃ env h, subject.start = some (env,h) ∧
      p.method.Trace f h p.expected (checkFields env checks) last
  | .privateGenerators subject checks =>
    ∃ w, subject.start = some w ∧
      p.method.Trace f w.heap p.expected (checkPrivate w.table checks) last

theorem Rich.run_iff (p : Rich) (f : Apply) (last : Store) :
    p.run f = some last ↔ p.Success f last := by
  unfold run Success
  cases p.body with
  | fields subject checks =>
    constructor
    · intro ok
      obtain ⟨⟨env,h⟩,start,run⟩ := bindSome ok
      exact ⟨env,h,start,(Entry.observe_iff _ _ _ _ _ _).mp run⟩
    · rintro ⟨env,h,init,run⟩
      simp only [init,Option.bind_eq_bind,Option.bind_some]
      exact (Entry.observe_iff _ _ _ _ _ _).mpr run
  | privateGenerators subject checks =>
    constructor
    · intro ok
      obtain ⟨w,start,run⟩ := bindSome ok
      exact ⟨w,start,(Entry.observe_iff _ _ _ _ _ _).mp run⟩
    · rintro ⟨w,init,run⟩
      simp only [init,Option.bind_eq_bind,Option.bind_some]
      exact (Entry.observe_iff _ _ _ _ _ _).mpr run

theorem Rich.Success.fields {p : Rich} {f : Apply} {last : Store}
    {subject : Fields.Subject} {checks : List Fields.Check}
    (ok : p.Success f last) (shape : p.body = .fields subject checks) :
    ∃ env made seen restored r events,
      subject.Ready env made ∧ WithProperties.Completes f made p.method.setup.tail seen ∧
      p.method.Recovered seen restored ∧
      p.method.Entered f restored r ∧ r.value = p.expected ∧
      Delivery (inspect p.expected (checkFields env checks)) p.method.generator
        r.value r.now r.whenReady last ∧ Fields.Completes env r.whenReady checks events last ∧
      events.length = checks.length := by
  rw [Success,shape] at ok
  obtain ⟨env,made,init,trace⟩ := ok
  obtain ⟨seen,restored,r,first,probe,call,eq,done,checked⟩ := trace.effects
  unfold checkFields at checked
  obtain ⟨⟨events,h⟩,ran,back⟩ := bindSome checked
  have result : h = last := Option.some.inj back
  subst h
  have history := Fields.completed ran
  exact ⟨env,made,seen,restored,r,events,Fields.Subject.ready init,first,probe,call,
    eq,done,history,history.count⟩

theorem Rich.Success.delegated {p : Rich} {f : Apply} {last : Store}
    {subject : PrivateGenerator.Subject} {checks : List PrivateGenerator.Check}
    (ok : p.Success f last) (shape : p.body = .privateGenerators subject checks) :
    ∃ w seen restored r events after,
      subject.Ready w ∧ WithProperties.Completes f w.heap p.method.setup.tail seen ∧
      p.method.Recovered seen restored ∧
      p.method.Entered f restored r ∧ r.value = p.expected ∧
      Delivery (inspect p.expected (checkPrivate w.table checks)) p.method.generator
        r.value r.now r.whenReady last ∧
      PrivateGenerator.Completes ⟨w.table,r.whenReady⟩ checks events after ∧ after.heap = last := by
  rw [Success,shape] at ok
  obtain ⟨w,init,trace⟩ := ok
  obtain ⟨seen,restored,r,first,probe,call,eq,done,checked⟩ := trace.effects
  unfold checkPrivate at checked
  obtain ⟨⟨events,after⟩,ran,back⟩ := bindSome checked
  exact ⟨w,seen,restored,r,events,after,PrivateGenerator.Subject.ready init,first,probe,call,
    eq,done,PrivateGenerator.completed ran,Option.some.inj back⟩

end JsProof.Test262.AsyncElements
