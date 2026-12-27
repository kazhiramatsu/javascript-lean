import Test262DefaultsBind
import Test262DefaultsBody

/-!
ECMA-262 (2025) 15.5.2. Parameter binding is eager for both ordinary
and generator calls. For a generator, normal binding creates a suspended
activation. The admitted generator bodies contain no yield, so their
first next call performs the body and completes the generator. The
iterator result is unused in this syntax.
-/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Defaults
open Values
open JsProof.Test262.Runtime (Lexeme)

inductive Launch where
  | entered (e : Env)
  | suspended (e : Env)
  | failed (why : Expected) (e : Env)
  deriving Repr

def dispatch (site : Site) (after : Env) : Status Unit → Launch
  | .raised kind => .failed kind after
  | .value () => if site.deferred then .suspended after else .entered after

def Program.start (p : Program) : Option Launch := do
  let args ← actuals p.setup p.call.args
  let (status,after) ← bindArgs (Env.enter p.setup p.params) p.params args
  return dispatch p.callee.site after status

def Started (p : Program) (l : Launch) : Prop :=
  ∃ args status e, actuals p.setup p.call.args = some args ∧
    Bound (Env.enter p.setup p.params) p.params args status e ∧
    l = dispatch p.callee.site e status

theorem started {p : Program} {l} (ok : p.start = some l) : Started p l := by
  rw [Program.start] at ok
  obtain ⟨args,values,ok⟩ := splitBind ok
  obtain ⟨⟨status,after⟩,binding,ok⟩ := splitBind ok
  cases ok
  exact ⟨args,status,after,values,bound binding,rfl⟩

theorem Started.suspended {p after} (ok : Started p (.suspended after)) :
    p.callee.site.deferred = true ∧ ∃ args, actuals p.setup p.call.args = some args ∧
      Bound (Env.enter p.setup p.params) p.params args (.value ()) after := by
  obtain ⟨args,status,e,read,binding,eq⟩ := ok
  cases status with
  | raised _ => cases eq
  | value u =>
    cases u
    rw [dispatch] at eq
    split at eq
    · rename_i gen
      cases eq
      exact ⟨gen,args,read,binding⟩
    · cases eq

theorem Started.failed {p kind after} (ok : Started p (.failed kind after)) :
    ∃ args, actuals p.setup p.call.args = some args ∧
      Bound (Env.enter p.setup p.params) p.params args (.raised kind) after := by
  obtain ⟨args,status,e,read,binding,eq⟩ := ok
  cases status with
  | raised _ => cases eq; exact ⟨args,read,binding⟩
  | value u =>
    cases u
    rw [dispatch] at eq
    split at eq <;> cases eq

theorem Started.entered {p after} (ok : Started p (.entered after)) :
    p.callee.site.deferred = false ∧ ∃ args, actuals p.setup p.call.args = some args ∧
      Bound (Env.enter p.setup p.params) p.params args (.value ()) after := by
  obtain ⟨args,status,e,read,binding,eq⟩ := ok
  cases status with
  | raised _ => cases eq
  | value u =>
    cases u
    rw [dispatch] at eq
    cases gen : p.callee.site.deferred with
    | true => rw [gen] at eq; cases eq
    | false => rw [gen] at eq; cases eq; exact ⟨rfl,args,read,binding⟩

def evaluate (p : Program) (e : Env) : Option (List Event × Globals) := do
  let (trace,after) ← runBody e p.body
  return (trace,after.globals)

def finish (p : Program) : Launch → Option (List Event × Globals)
  | .failed kind e =>
    if p.call.catches = some kind then some ([.caught kind],e.globals) else none
  | .entered e =>
    if p.call.catches = none ∧ p.call.resume = false then evaluate p e else none
  | .suspended e =>
    if p.call.catches = none then
      if p.call.resume then evaluate p e else some ([],e.globals)
    else none

inductive Delivered (p : Program) : Launch → List Event → Globals → Prop where
  | caught : p.call.catches = some kind →
      Delivered p (.failed kind e) [.caught kind] e.globals
  | ordinary : p.call.catches = none → p.call.resume = false → Ran e p.body trace final →
      Delivered p (.entered e) trace final.globals
  | paused : p.call.catches = none → p.call.resume = false →
      Delivered p (.suspended e) [] e.globals
  | resumed : p.call.catches = none → p.call.resume = true → Ran e p.body trace final →
      Delivered p (.suspended e) trace final.globals

theorem evaluated {p e trace globals} (ok : evaluate p e = some (trace,globals)) :
    ∃ after, Ran e p.body trace after ∧ globals = after.globals := by
  rw [evaluate] at ok
  obtain ⟨⟨events,after⟩,did,ok⟩ := splitBind ok
  cases ok
  exact ⟨after,ran did,rfl⟩

theorem delivered {p l trace globals} (ok : finish p l = some (trace,globals)) :
    Delivered p l trace globals := by
  cases l with
  | failed kind e =>
    rw [finish] at ok
    split at ok
    · rename_i caught
      cases ok
      exact .caught caught
    · cases ok
  | entered e =>
    rw [finish] at ok
    split at ok
    · rename_i flags
      obtain ⟨after,did,eq⟩ := evaluated ok
      cases eq
      exact .ordinary flags.1 flags.2 did
    · cases ok
  | suspended e =>
    rw [finish] at ok
    split at ok
    · rename_i direct
      cases next : p.call.resume with
      | false => rw [next] at ok; cases ok; exact .paused direct next
      | true =>
        rw [next] at ok
        obtain ⟨after,did,eq⟩ := evaluated ok
        cases eq
        exact .resumed direct next did
    · cases ok

theorem Delivered.early {p : Program} {l trace globals why}
    (caught : p.call.catches = some why) (done : Delivered p l trace globals) :
    ∃ e, l = .failed why e ∧ trace = [.caught why] ∧ globals = e.globals := by
  cases done with
  | caught expected =>
    cases caught.symm.trans expected
    exact ⟨_,rfl,rfl,rfl⟩
  | ordinary direct _ _ | paused direct _ | resumed direct _ _ =>
    cases caught.symm.trans direct

theorem Delivered.no_resume {p e trace globals}
    (ok : Delivered p (.suspended e) trace globals) (stopped : p.call.resume = false) :
    trace = [] ∧ globals = e.globals := by
  cases ok with
  | paused => exact ⟨rfl,rfl⟩
  | resumed _ next => cases stopped.symm.trans next
end JsProof.Test262.Defaults
