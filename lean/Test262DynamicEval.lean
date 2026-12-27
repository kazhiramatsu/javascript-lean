import Test262DynamicEvalRead

/-!
The dynamic specifier is read only from the string evaluated at the caller's lexical site. The host resolves it relative to that original Script, loads the supplied JavaScript graph and returns its namespace. All synchronous and asynchronous checks are counted, and the single terminal observer is distinguished from the import promise.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DynamicEval
open Values
open Modules (File)
open DynamicArgument (Namespace guard_ok)
open DynamicHandledThen (Report)
open Objects.Assign (bind_some_iff)

structure Trial where
  p : Program
  path : Text
  ns : Namespace
  answer : Verdict
  deriving Repr

def evaluate (root dep : File) : Option Trial := do
  let p ← script false root.source
  let path ← body p.evalText
  guard (decide (Modules.Parse.ascii path = some dep.name))
  let ns ← DynamicArgument.load root.name dep
  guard (decide (ModuleLive.get ns.slots ⟨dep.name,ModuleLive.namespaceKey⟩ =
    some (.value (.space dep.name))))
  return ⟨p,path,ns,← observe ns p.claims⟩

def outer (strict : Bool) (root : File) : Context := ⟨root.name,strict,0,0⟩

def client (c : Context) (p : Program) (m : Namespace) : Option (Nat × Report) := do
  let r ← perform c {} p.evalText
  let .promise id := r.value | none
  let props ← DynamicNativePromise.inspect r.calls.tasks id false
  let answer ← observe m p.claims
  return (props+answer.count,← DynamicHandledThen.drive r.calls.tasks id answer.passed)

structure Graph (strict : Bool) (root dep : File) (q : Trial) : Prop where
  caller : Caller strict root.source q.p
  source : Code q.p.evalText q.path
  request : Modules.Parse.ascii q.path = some dep.name
  loaded : DynamicArgument.Loaded root.name dep q.ns
  object : ModuleLive.get q.ns.slots ⟨dep.name,ModuleLive.namespaceKey⟩ =
    some (.value (.space dep.name))
  assertions : observe q.ns q.p.claims = some q.answer

theorem graph {root dep q} (ok : evaluate root dep = some q)
    (strict : Bool) : Graph strict root dep q := by
  unfold evaluate at ok
  obtain ⟨_,parse,ok⟩ := bind_some_iff.mp ok
  obtain ⟨_,evalText,ok⟩ := bind_some_iff.mp ok
  obtain ⟨_,spec,ok⟩ := bind_some_iff.mp ok
  obtain ⟨_,load,ok⟩ := bind_some_iff.mp ok
  obtain ⟨_,found,ok⟩ := bind_some_iff.mp ok
  obtain ⟨_,steps,ok⟩ := bind_some_iff.mp ok
  cases ok
  exact ⟨both parse strict,read evalText,of_decide_eq_true (guard_ok spec),
    DynamicArgument.loaded load,of_decide_eq_true (guard_ok found),steps⟩

theorem Graph.run {strict root dep q} (h : Graph strict root dep q) :
    ∃ r, client (outer strict root) q.p q.ns = some (2+q.answer.count,r) ∧
      DynamicHandledThen.Observed q.answer.passed r := by
  have progress := resumed h.source (outer strict root) {}
  have identity := DynamicNativePromise.available progress.pending
  obtain ⟨r,done,ok⟩ := DynamicHandledThen.run q.answer.passed
  refine ⟨r,?_,ok⟩
  unfold client
  refine bind_some_iff.mpr ⟨_,progress.steps,?_⟩
  refine bind_some_iff.mpr ⟨_,identity.checked false,?_⟩
  refine bind_some_iff.mpr ⟨_,h.assertions,?_⟩
  exact bind_some_iff.mpr ⟨_,done,rfl⟩

theorem Graph.wrong {strict root dep q} (h : Graph strict root dep q) (bad : q.answer.passed = false) :
    ∃ r, client (outer strict root) q.p q.ns = some (2+q.answer.count,r) ∧
      r.notices = [[.testError 0]] ∧ r.state.unhandled = [] := by
  obtain ⟨r,done,out⟩ := h.run
  rw [bad] at out
  exact ⟨r,done,out.done,out.quiet.1⟩

def check : List File → Bool
  | [root,dep] => match evaluate root dep with
    | some q => q.answer.passed
    | none => false
  | _ => false

structure Completed (strict : Bool) (root dep : File) (q : Trial) : Prop where
  files : Graph strict root dep q
  direct : Evaluated (outer strict root) {} q.p.evalText q.path
    (response (outer strict root) {} q.path)
  identity : DynamicNativePromise.Observed (response (outer strict root) {} q.path).calls.tasks 0
  values : All q.ns q.p.claims
  complete : ∃ r, client (outer strict root) q.p q.ns = some (2+q.p.claims.length,r) ∧
    DynamicHandledThen.Observed true r

def Pass (strict : Bool) (files : List File) :=
  ∃ root dep q, files = [root,dep] ∧ Completed strict root dep q

theorem sound {files} (ok : check files = true) : ∀ strict, Pass strict files := by
  intro strict
  match files with
  | [] | [_] | _::_::_::_ => cases ok
  | [root,dep] =>
    rw [check] at ok
    cases cert : evaluate root dep with
    | none => rw [cert] at ok; cases ok
    | some q =>
      rw [cert] at ok
      change q.answer.passed = true at ok
      have h := graph cert strict
      have direct := resumed h.source (outer strict root) {}
      obtain ⟨count,values⟩ := every h.assertions ok
      refine ⟨root,dep,q,rfl,h,direct,DynamicNativePromise.available direct.pending,values,?_⟩
      have step := h.run
      rw [count,ok] at step
      exact step

theorem Completed.clean {strict root dep q} (h : Completed strict root dep q) :
    ∃ r, client (outer strict root) q.p q.ns = some (2+q.p.claims.length,r) ∧
      r.script = .promise 2 ∧ r.notices = [[.scalar .undef]] ∧
      r.state.queue = [] ∧ r.state.unhandled = [] := by
  obtain ⟨r,step,out⟩ := h.complete
  exact ⟨r,step,out.script,out.done,out.quiet.2,out.quiet.1⟩

end JsProof.Test262.DynamicEval
