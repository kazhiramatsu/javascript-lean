import Test262DynamicErroredRead

/-!
One dependency, an arbitrary number of repeated imports and a fresh native promise at each call. All assertions await the helper, and the script registers its single asynchronous completion. The projection observes the Script return separately from the callback's eventual completion.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DynamicErrored
open Values
open Modules (File)
open ModuleDynamic (returned)
open Objects.Assign (bind_some_iff)

def verify (root dep : File) : Option (Program × Text × Failure) := do
  let p ← script false root.source
  guard (decide (Modules.Parse.ascii p.path = some dep.name))
  guard ((DynamicArgument.host root.name dep).valid dep.name)
  let msg ← dependency dep.source
  return (p,msg,← evaluate dep.name msg)

def check : List File → Bool
  | [root,dep] => (verify root dep).isSome
  | _ => false

-- asyncTest returns undefined after registering handlers on the
-- function's promise. Its fulfillment branch later calls $DONE().
def client (p : Program) (f : Failure) (timing : Nat → Bool) :
    Option (Async.Value × Session × List (List Async.Value) × DynamicActive.Tasks) := do
  let s ← series p.path (some f) timing (p.more+2)
  let (calls,t) ← notify
  return (.scalar .undef,s,calls,t)

structure Completed (strict : Bool) (root dep : File) (p : Program) (msg : Text) (f : Failure) :
    Prop where
  caller : Caller strict root.source p
  resolution : Modules.Parse.ascii p.path = some dep.name
  valid : (DynamicArgument.host root.name dep).valid dep.name = true
  throwing : Throws dep.source msg
  linked : ModuleEffects.Evaluated model [⟨dep.name,msg⟩] dep.name (some f)
  reason : f = cause msg
  fresh : Created msg f
  run : ∀ timing, ∃ s t, client p f timing = some (.scalar .undef,s,[[]],t) ∧
    Clean p.path msg timing (p.more+2) s ∧
    t.lookup 1 = some (.settled returned) ∧ t.unhandled = [] ∧ t.queue = []

theorem verified {root dep p msg f} (ok : verify root dep = some (p,msg,f)) (strict : Bool) :
    Completed strict root dep p msg f := by
  unfold verify at ok
  obtain ⟨_,parsed,ok⟩ := bind_some_iff.mp ok
  obtain ⟨_,matched,ok⟩ := bind_some_iff.mp ok
  obtain ⟨_,valid,ok⟩ := bind_some_iff.mp ok
  obtain ⟨_,source,ok⟩ := bind_some_iff.mp ok
  obtain ⟨_,result,ok⟩ := bind_some_iff.mp ok
  cases ok
  have reason := evaluated_cause result
  refine ⟨both parsed strict,of_decide_eq_true (DynamicArgument.guard_ok matched),
    DynamicArgument.guard_ok valid,reads_throw source,evaluated result,reason,?_,?_⟩
  · rw [reason]; exact created _
  · intro timing
    obtain ⟨s,steps,clean⟩ := complete_series result _ timing p.more
    obtain ⟨t,done,returnedToTest,quiet,idle⟩ := clean.complete
    refine ⟨s,t,?_,clean,returnedToTest,quiet,idle⟩
    unfold client
    exact bind_some_iff.mpr ⟨s,steps,bind_some_iff.mpr ⟨_,done,rfl⟩⟩

def Pass (strict : Bool) (files : List File) :=
  ∃ root dep p msg f, files = [root,dep] ∧ Completed strict root dep p msg f

theorem sound {files} (ok : check files = true) : ∀ strict, Pass strict files := by
  intro strict
  match files with
  | [] | [_] | _::_::_::_ => cases ok
  | [root,dep] =>
    rw [check] at ok
    cases res : verify root dep with
    | none => rw [res] at ok; cases ok
    | some answer =>
      obtain ⟨p,msg,f⟩ := answer
      exact ⟨root,dep,p,msg,f,rfl,verified res strict⟩

theorem Completed.shared_reason {strict root dep p msg f}
    (h : Completed strict root dep p msg f) (timing : Nat → Bool) :
    ∃ s t, client p f timing = some (.scalar .undef,s,[[]],t) ∧
      s.cache.evaluations = 1 ∧ s.calls.tasks.fresh = p.more+2 ∧
      s.calls.requests = requests p.path (p.more+2) ∧
      s.calls.tasks.unhandled = [] ∧
      ∀ i, i < p.more+2 → s.calls.tasks.lookup i = some (.settled f.outcome) := by
  obtain ⟨s,t,run,clean,_⟩ := h.run timing
  have state := clean.after.registry
  refine ⟨s,t,run,clean.once,state.count,state.requestsSent,state.handled,?_⟩
  rw [h.reason]
  exact state.identity

end JsProof.Test262.DynamicErrored
