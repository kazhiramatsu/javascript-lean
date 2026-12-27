import Test262DynamicThisClient

/-!
Connect the two complete source files to resolution of the exact request and ordinary linking, execution and namespace observations. The strict and non-strict runs share the same module and callback observations. Preserve the distinct raw this values.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DynamicThis
open Values
open DynamicArgument (Namespace guard_ok Loaded load)
open Modules (File)
open Objects.Assign (bind_some_iff)

structure Run where
  fn : Program
  request : Request
  ns : Namespace
  reply : Reply
  deriving Repr

def execute (strict : Bool) (caller dep : File) : Option Run := do
  let p ← script strict caller.source
  let req ← issue strict p.path
  guard (decide (Modules.Parse.ascii req.path = some dep.name))
  let m ← load caller.name dep
  let r ← drive p.fn (inspect p m)
  pure ⟨p,req,m,r⟩

def passes (r : Run) : Bool := decide (r.reply.notices = [[.scalar .undef]])

def check : List File → Bool
  | [caller,dep] => (execute false caller dep).any passes
  | _ => false

structure Ready (strict : Bool) (caller dep : File) (p : Program) (m : Namespace) (r : Reply) : Prop where
  source : Parsed strict caller.source p
  converted : Projected (enter strict realm p.path).2 (sent strict p.path).receiver p.path
  request : issue strict p.path = some (sent strict p.path)
  resolved : Modules.Parse.ascii p.path = some dep.name
  graph : Loaded caller.name dep m
  first : m.read p.first.key = some (.value (.scalar p.first.expected))
  second : m.read p.second.key = some (.value (.scalar p.second.expected))
  completion : Lifecycle p.fn true r
  execution : execute strict caller dep = some ⟨p,sent strict p.path,m,r⟩

def Pass (strict : Bool) (files : List File) : Prop :=
  ∃ caller dep p m r, files = [caller,dep] ∧ Ready strict caller dep p m r

theorem valid {caller dep result} (step : execute false caller dep = some result)
    (ok : passes result = true) :
    ∀ strict, Ready strict caller dep result.fn result.ns result.reply := by
  unfold execute at step
  obtain ⟨p,scriptOk,step⟩ := bind_some_iff.mp step
  obtain ⟨req,ask,step⟩ := bind_some_iff.mp step
  obtain ⟨_,same,step⟩ := bind_some_iff.mp step
  obtain ⟨m,loaded,step⟩ := bind_some_iff.mp step
  obtain ⟨r,done,step⟩ := bind_some_iff.mp step
  cases step
  cases Option.some.inj ((issued false p.path).symm.trans ask)
  have resolution : Modules.Parse.ascii p.path = some dep.name :=
    of_decide_eq_true (guard_ok same)
  obtain ⟨out,call,proof⟩ := lifecycle p.fn (inspect p m)
  cases Option.some.inj (done.symm.trans call)
  have yes : inspect p m = true := by
    have notice : r.notices = [[.scalar .undef]] := of_decide_eq_true ok
    rw [proof.notices] at notice
    cases branch : inspect p m with
    | true => rfl
    | false => rw [branch] at notice; cases notice
  rw [yes] at proof
  have reads := observations yes
  intro strict
  have source := parsed scriptOk strict
  refine ⟨source,converted _ _,issued _ _,resolution,DynamicArgument.loaded loaded,
    reads.1,reads.2,proof,?_⟩
  unfold execute
  refine bind_some_iff.mpr ⟨_,source.read,?_⟩
  refine bind_some_iff.mpr ⟨_,issued _ _,?_⟩
  refine bind_some_iff.mpr ⟨(),?_,?_⟩
  · change guard (f := Option) (decide (Modules.Parse.ascii p.path = some dep.name) = true) = _
    rw [resolution]
    exact ite_eq_left (decide_eq_true rfl)
  exact bind_some_iff.mpr ⟨_,loaded,bind_some_iff.mpr ⟨_,done,rfl⟩⟩

theorem sound {files} (ok : check files = true) : ∀ strict, Pass strict files := by
  unfold check at ok
  split at ok
  · rename_i caller dep
    cases step : execute false caller dep with
    | none => rw [step] at ok;cases ok
    | some result =>
      rw [step] at ok
      exact fun strict => ⟨caller,dep,_,_,_,rfl,valid step ok strict⟩
  · cases ok

theorem both {caller dep} (ok : check [caller,dep] = true) :
    ∃ p m r, (∀ strict, Ready strict caller dep p m r) ∧
      (sent false p.path).receiver ≠ (sent true p.path).receiver ∧
      (sent false p.path).path = (sent true p.path).path ∧
      r.notices = [[.scalar .undef]] ∧ r.out.state.unhandled = [] := by
  rw [check] at ok
  cases step : execute false caller dep with
  | none => rw [step] at ok;cases ok
  | some result =>
    rw [step] at ok
    have yes := valid step ok
    have life := (yes false).completion
    exact ⟨_,_,_,yes,Ne.symm (distinct _),rfl,life.notices,life.certificate.quiet⟩

end JsProof.Test262.DynamicThis
