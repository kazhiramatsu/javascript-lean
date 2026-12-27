import Test262ClassBindingsStability

/-!
Source-level consequences. The selected method closes over the inner
binding even after the outer holder has been reassigned. A ReferenceError
observation identifies the modeled heritage read at the matching name.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ClassBindings
open Values Objects

theorem method_scope {ms k f} (ok : Defaults.lookup k (methodTable ms) = some f) :
    f.scope = .inside := by
  induction ms with
  | nil => cases ok
  | cons m ms ih =>
    cases m with
    | method key probe =>
      rw [methodTable,Defaults.lookup] at ok
      split at ok
      · cases ok; rfl
      · exact ih ok
    | block | field | hidden => exact ih ok

theorem Executed.prototype {d r} (ran : Executed d r) {x k f}
    (holder : r.result.final.outside x = some .constructor)
    (method : Defaults.lookup k (methodTable d.members) = some f) :
    Selected r.result.final (.member x k) f ∧ f.scope = .inside := by
  have hit : Defaults.lookup k r.result.final.methods = some f := by
    rw [ran.final.2.2]; exact method
  exact ⟨.prototype holder (data_read ..) hit (data_read ..),method_scope method⟩

theorem Executed.method_call {d r} (ran : Executed d r) {x k f}
    (holder : r.result.final.outside x = some .constructor)
    (method : Defaults.lookup k (methodTable d.members) = some f) :
    Path.invoke r.result.final (.member x k) = f.invoke r.result.final := by
  have hit : Path.resolve r.result.final (.member x k) = some f := by
    rw [Path.resolve,holder]
    change Defaults.lookup k r.result.final.methods = _
    rw [ran.final.2.2]; exact method
  rw [Path.invoke,hit]; rfl

theorem Executed.method_reads {d r} (ran : Executed d r) {x k f y}
    (holder : r.result.final.outside x = some .constructor)
    (name : d.form.inner = some y)
    (method : Defaults.lookup k (methodTable d.members) = some f) (action : f.action = .read y) :
    Path.invoke r.result.final (.member x k) = some (.value .constructor,r.result.final) := by
  have scope := method_scope method
  rw [ran.method_call holder method]
  obtain ⟨reg,probe⟩ := f
  change reg = .inside at scope
  change probe = .read y at action
  cases scope
  cases action
  exact (ran.retained name .null).1

theorem Executed.method_immutable {d r} (ran : Executed d r) {x k f y v}
    (holder : r.result.final.outside x = some .constructor)
    (name : d.form.inner = some y)
    (method : Defaults.lookup k (methodTable d.members) = some f) (action : f.action = .write y v) :
    Path.invoke r.result.final (.member x k) = some (.typeError,r.result.final) := by
  have scope := method_scope method
  rw [ran.method_call holder method]
  obtain ⟨reg,probe⟩ := f
  change reg = .inside at scope
  change probe = .write y v at action
  cases scope
  cases action
  exact (ran.retained name v).2

inductive Checked : List Observation → Prop where
  | done : Checked []
  | same : Checked rest → Checked (.same v v :: rest)
  | throws : Checked rest → Checked (.typeError :: rest)

theorem AllObserved.checked {s steps result} (ok : AllObserved s steps result) :
    Checked result.events := by
  induction ok with
  | done => exact .done
  | next head _ ih =>
    cases head with
    | alias | write | call => exact ih
    | same => exact .same ih
    | throws => exact .throws ih

theorem Pass.cases {strict effective} (ok : Pass strict effective) :
    ∃ ts, LexedWith lexAll strict effective ts ∧
      ((∃ p, parse ts = some (.early p) ∧ p.parent = p.name ∧ p.result = some .referenceError) ∨
       (∃ d r, parse ts = some (.definition d) ∧ Executed d r ∧
         r.result.final.inner = d.form.inner ∧ r.result.final.ready = true ∧
         Checked r.result.events)) := by
  obtain ⟨ts,p,seen,read,_,out,done⟩ := ok
  refine ⟨ts,seen,?_⟩
  cases done with
  | early got hit => exact .inl ⟨_,read,hit,got⟩
  | definition run _ => exact .inr ⟨_,_,read,run,run.final.1,run.final.2.1,run.observed.checked⟩
end JsProof.Test262.ClassBindings
